import Splay.FlankSwitch
import Audits.HorizontalSquare

/-! A chronological restriction of the actual low-activity, short-lag
postdeath receipts avoids the horizontal tuple oscillator. Rows and
columns can be independently compressed with any strictly increasing maps. -/
namespace DequeSplay
open DequeMatrix DequeOscMatrix DequeHorizontal
namespace Trace

structure ReceiptRows (H : Trace) (lagBound activityBound : Nat) where
  entries : Nat→List H.Receipt
  owner : ∀r e, e∈entries r → e.donor=r
  order : ∀r, (entries r).Pairwise (fun a b=>a.acquire<b.acquire)
  lag : ∀r e, e∈entries r →
    ((entries r).filter (fun b=>decide (e.date<b.acquire ∧ b.acquire<e.acquire))).length<lagBound
  activity : ∀r e, e∈entries r → (H.farTimes e.target).length≤activityBound

namespace ReceiptRows
variable {H : Trace} {k K : Nat}

def matrix (L : H.ReceiptRows k K) (R C : Nat→Nat) : Matrix :=
  fun i j=>(L.entries (R i)).any (fun e=>e.date==C j)

theorem hit {L : H.ReceiptRows k K} {R C : Nat→Nat} {i j} (h : L.matrix R C i j=true) :
    ∃e, e∈L.entries (R i) ∧ e.donor=R i ∧ e.date=C j := by
  obtain ⟨e,m,d⟩ := List.any_eq_true.mp h
  exact ⟨e,m,L.owner _ _ m,by simpa using d⟩

def straddlers (L : H.ReceiptRows k K) (r s : Nat) :=
  (L.entries r).filter (fun e=>decide (e.date<s ∧ s<e.acquire))

theorem straddlers_le (L : H.ReceiptRows k K) (r s : Nat) :
    (L.straddlers r s).length≤k := by
  apply straddle_bound _ Receipt.acquire Receipt.date s k
  · exact (L.order r).sublist (List.filter_sublist ..)
  · intro a m
    simpa using (List.mem_filter.mp m).2
  · intro a m
    have bound := L.lag r a (List.mem_filter.mp m).1
    have sub := (List.filter_sublist (p:=fun e=>decide (e.date<s ∧ s<e.acquire)) (l:=L.entries r)).filter
      (fun e=>decide (a.date<e.acquire ∧ e.acquire<a.acquire))
    exact Nat.lt_of_le_of_lt sub.length_le bound

/-- All except at most k columns of a later donor satisfy the return order
with an earlier receipt. Distinct physical low-column names are counted once. -/
theorem ordered_or_death (L : H.ReceiptRows k K) {R C : Nat→Nat} {r c j} (x : H.Receipt)
    (within : j<r) (late : x.donor<R j)
    (cols : ∀a b, a<b → b<c → C a<C b) (js : List Nat) (ord : js.Pairwise (·<·))
    (capped : ∀z∈js, z<c ∧ x.date<C z ∧ C z<x.donor ∧ L.matrix R C j z=true)
    (many : k<js.length) : x.target≤R j := by
  apply Nat.le_of_not_gt; intro wrong
  have distinct : (js.map C).Nodup := by
    apply List.pairwise_map.mpr
    exact ord.imp_of_mem (fun {_ b} _ mb lt=>Nat.ne_of_lt (cols _ b lt (capped _ mb).1))
  have sub : js.map C ⊆ (L.straddlers (R j) x.donor).map Receipt.date := by
    intro z mz
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp mz
    obtain ⟨_,fx,old,bit⟩ := capped i mi
    obtain ⟨y,my,row,date⟩ := hit bit
    have past := receipt_straddles x y (by omega) (by omega) (by omega) (by omega)
    exact List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨my,by simp [date,old,past]⟩,date⟩
  have a := distinct.length_le_of_subset sub
  simp only [List.length_map] at a
  have b := L.straddlers_le (R j) x.donor
  omega

/-- Every literal chronological rectangle satisfies the physical oscillator.
Only a single physical donor row carries the required middle tuple. -/
theorem avoids (L : H.ReceiptRows k K) {r c : Nat} (R C : Nat→Nat)
    (rows : ∀a b, a<b → b<r → R a<R b) (cols : ∀a b, a<b → b<c → C a<C b) :
    AvoidMany (K+2) (k+1) (L.matrix R C) r c := by
  classical
  intro G js sorted inside
  apply Nat.lt_of_not_ge; intro many
  have nonempty : js≠[] := by rintro rfl; simp at many
  let j := js.head nonempty
  have inj : j∈js := List.head_mem nonempty
  have crosses := inside j inj
  have cf := cols _ _ crosses.1 (by have := G.guard.colBound; omega)
  have fg := cols _ _ crosses.2.1 G.guard.colBound
  obtain ⟨guard,_,gRow,gDate⟩ := hit G.guard.hit
  obtain ⟨x,mx,xRow,xDate⟩ := hit G.center.hit
  have hGuard := guard.tagOnCapture.1
  have guardTime := guard.before
  have gFirst := rows _ _ G.early G.center.rowBound
  have mid := rows _ _ G.middle G.laterBound
  have dead : x.target≤R G.later := L.ordered_or_death x G.laterBound (by omega) cols js sorted
    (fun z m=>by
      obtain ⟨lo,hi,bit⟩ := inside _ m
      have zb : z<c := by have := G.guard.colBound; omega
      have xz := cols _ _ lo zb
      have zg := cols _ _ hi G.guard.colBound
      exact ⟨zb,by omega,by omega,bit⟩) (by omega)
  let read := fun (h : Mark (L.matrix R C) r c)=>Classical.choose (hit h.hit)
  have info (h : Mark (L.matrix R C) r c) :
      read h∈L.entries (R h.row) ∧ (read h).donor=R h.row ∧ (read h).date=C h.col :=
    Classical.choose_spec (hit h.hit)
  let a := fun i=>read (G.p i)
  let b := fun i=>read (G.q i)
  have old : ∀i, x.date<(a i).donor ∧ x.date<(b i).donor := by
    intro i
    have ha := (info (G.p i)).2.1; have hb := (info (G.q i)).2.1
    have left := rows _ _ (G.leftRows i).1 (G.p i).rowBound
    have right := rows _ _ (G.rightRows i) (G.q i).rowBound
    dsimp [a,b]; omega
  have intervals : ∀i, (a i).date<(b i).date ∧ (b i).date<x.date := by
    intro i
    have ha := (info (G.p i)).2.2; have hb := (info (G.q i)).2.2
    have lo := cols _ _ (G.arms i).1 (G.q i).colBound
    have hi := cols _ _ (G.arms i).2 G.center.colBound
    dsimp [a,b]; omega
  have lower : ∀i, (a i).target<x.target := by
    intro i
    have xa := old i; have fs := intervals i
    have stop := x.target_after
    have upperRow := rows _ _ (G.leftRows i).2 G.center.rowBound
    have donor := (info (G.p i)).2.1
    have val := (a i).valid
    apply H.below_later_tag (by omega : (a i).donor+1≤H.n) (a i).tagOnRelease (by omega)
      (by omega) x.tagOnCapture.2.1 _ (a i).released
    dsimp [a]; omega
  have upper : ∀i, x.target<(b i).target := by
    intro i
    have bigger := rows _ _ (G.rightRows i) (G.q i).rowBound
    have terminal := (b i).target_after
    have eq := (info (G.q i)).2.1
    change x.target<(read (G.q i)).target
    change (read (G.q i)).donor<(read (G.q i)).target at terminal
    omega
  have apart : ∀i j, i<j → (b i).date<(a j).date := by
    intro i j less
    have l := cols _ _ (G.order i j less) (G.p j).colBound
    have u := (info (G.q i)).2.2; have v := (info (G.p j)).2.2
    dsimp [a,b]; omega
  have expensive := flanking_activity x a b lower upper intervals apart old
  have cap := L.activity _ x mx
  omega

theorem rectangle_budget (L : H.ReceiptRows k K) {r c : Nat} (R C : Nat→Nat)
    (rows : ∀a b, a<b → b<r → R a<R b) (cols : ∀a b, a<b → b<c → C a<C b) :
    mass (L.matrix R C) r c ≤ (k+1)*((5*chunkCoefficient)*((K+2)*max r c)+r) :=
  horizontal_rectangle (by omega) (by omega) (L.avoids R C rows cols)

end ReceiptRows
end Trace
end DequeSplay

