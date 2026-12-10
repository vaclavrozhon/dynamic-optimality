import Splay.SummableSnapshot

/-! Counting actual durable receipts with long physical capture lag under arbitrary row masks. -/
namespace DequeSplay.Relaxed.Trace.Summable
open Forest ScalarMatching Finset
variable {κ : Nat}
noncomputable section

def paidRowsize (H : Trace κ) (t : Nat) :=
  if H.pairs t=[] then 0 else (H.atTime t).roots.length

def volume (H : Trace κ) := ∑t∈Finset.range H.n,paidRowsize H t

def Meter {H : Trace κ} (e : H.Receipt) (d : Nat) := (e.donor,e.target)∈(mask H e.acquire).marked d

local instance {H : Trace κ} (e : H.Receipt) (d : Nat) : Decidable (Meter e d) := Classical.propDecidable _

theorem marked_rows (H : Trace κ) (d : Nat) (t : Nat) :
    d*((mask H t).marked d).length≤2*paidRowsize H t := by
  by_cases empty : H.pairs t=[]
  · simp [paidRowsize,mask,empty,SpineMatch.marked,SpineMatch.slots,SplayHoleDensity.bad,SplayHoleDensity.flags]
  · obtain ⟨kids,shape,_⟩:=mask_eq empty
    have bill:=(mask H t).marked_budget d
    simp only [paidRowsize,empty,↓reduceIte,shape]
    simp only [Forest.roots,List.length_cons,SpineMatch.physical_rowsize]
    omega

theorem marked_receipts (H : Trace κ) (d : Nat) :
    d*(Finset.univ.filter (fun e : H.Receipt=>Meter e d)).card≤2*volume H := by
  classical
  let rows:=Finset.range H.n
  let target:=rows.sigma (fun t=>((mask H t).marked d).toFinset)
  have inj:=Finset.card_le_card_of_injOn (s:=Finset.univ.filter (fun e:H.Receipt=>Meter e d))
    (t:=target) Receipt.pairCode (by
      intro e mem
      exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (lt_trans e.before e.valid),
        List.mem_toFinset.mpr (Finset.mem_filter.mp mem).2⟩) (Receipt.pairCode_inj H).injOn
  calc
    _ ≤ d*target.card:=Nat.mul_le_mul_left d inj
    _ = ∑t∈rows,d*((mask H t).marked d).toFinset.card:=by rw [Finset.card_sigma,Finset.mul_sum]
    _ ≤ ∑t∈rows,2*paidRowsize H t:=by
      apply Finset.sum_le_sum
      intro t _
      exact (Nat.mul_le_mul_left d (List.toFinset_card_le _)).trans (marked_rows H d t)
    _ = _:=by simp [volume,rows,Finset.mul_sum]

theorem regular_lag (H : Trace κ) (d : Nat) (receipts : Finset H.Receipt)
    (regular : ∀e∈receipts,¬Meter e d) :
    (∑e∈receipts,e.trueLag)≤200000*(3*d+2)*volume H := by
  classical
  have visible (e : H.Receipt) (mem : e∈receipts) (u : Nat) (tick : u∈e.lagRows) :
      (e.donor,e.target)∈chosen H u e.acquire d := by
    obtain ⟨_,early,late,z,won⟩:=e.lagRows_iff.mp tick
    have actual:=lag_pair_paid e early late won
    have good : Good H u e.acquire d:=⟨_,actual,regular e mem⟩
    simpa [chosen,good] using actual
  let B:=200000*(3*d+2)
  let pairsAtCut:=fun u t=>chosen H u t d
  let rows := Finset.range H.n
  let used (u : ℕ) := receipts.filter (fun e=>u∈e.lagRows)
  have natRange : (List.range H.n).toFinset=rows := by ext u; simp [rows]
  have shift (e : H.Receipt) : (∑u∈rows, if u∈e.lagRows then 1 else 0) = e.trueLag := by
    rw [← Finset.sum_filter]
    have eq : rows.filter (fun u=>u∈e.lagRows)=e.lagRows := by
      ext u
      exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr ((e.lagRows_iff.mp h).1),h⟩⟩
    simp [eq,Receipt.trueLag]
  have mass : (∑ e∈receipts,e.trueLag) = ∑u∈rows,(used u).card := by
    calc
      _ = ∑e∈receipts,∑u∈rows,if u∈e.lagRows then 1 else 0 := Finset.sum_congr rfl (fun e _=>(shift e).symm)
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro u _
        simp [used]
  have per (u : ℕ) (hu : u∈rows) : (used u).card ≤ B*paidRowsize H u := by
    by_cases ne : (used u).Nonempty
    · obtain ⟨e,he⟩ := ne
      obtain ⟨_,_,_,z,k⟩ := e.lagRows_iff.mp (Finset.mem_filter.mp he).2
      have has : H.pairs u ≠ [] := List.ne_nil_of_mem k
      let target := rows.sigma (fun t=>(pairsAtCut u t).toFinset)
      have injection := Finset.card_le_card_of_injOn (s := used u) (t := target) Receipt.pairCode (by
        intro d hd
        obtain ⟨dr,tick⟩ := Finset.mem_filter.mp hd
        exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (lt_trans d.before d.valid),
          List.mem_toFinset.mpr (visible d dr u tick)⟩) (by
        intro a _ b _ eq
        exact Receipt.pairCode_inj H eq)
      have atoms : target.card ≤ ∑t∈rows,(pairsAtCut u t).length := by
        rw [Finset.card_sigma]
        exact Finset.sum_le_sum (fun t _ => List.toFinset_card_le _)
      have tar:=snapshot_cost H u d (Finset.mem_range.mp hu).le
      simpa [paidRowsize,has] using injection.trans (atoms.trans tar)
    · simp [Finset.not_nonempty_iff_eq_empty.mp ne]
  have all := Finset.sum_le_sum per
  rw [← Finset.mul_sum] at all
  simpa [mass,volume,rows,B] using all

def long (H : Trace κ) (d : Nat) :=
  Finset.univ.filter (fun e : H.Receipt=>d*d≤e.trueLag)

theorem lag_tail (H : Trace κ) (d : Nat) (pos : 0<d) :
    d*(long H d).card≤1000002*volume H := by
  classical
  let M:=Finset.univ.filter (fun e:H.Receipt=>Meter e d)
  let C:=(long H d).filter (fun e=>¬Meter e d)
  have sub : long H d⊆M∪C := by
    intro e em
    by_cases ep:Meter e d <;> simp [M,C,em,ep]
  have cards:=(Finset.card_le_card sub).trans (Finset.card_union_le ..)
  have mass:=marked_receipts H d
  have upper:=regular_lag H d C (fun e em=>(Finset.mem_filter.mp em).2)
  have lower : (d*d)*C.card ≤ ∑e∈C,e.trueLag := by
    calc
      _ = ∑_e∈C,d*d:=by simp [Nat.mul_comm]
      _ ≤ _:=by
        apply Finset.sum_le_sum
        intro e em
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp em).1).2
  have lo := lower.trans upper
  have upgrade : d*(d*C.card)≤ d*(1000000*volume H) := by
    rw [←Nat.mul_assoc]
    apply lo.trans
    have widen:= Nat.mul_le_mul_left (200000*volume H) (show 3*d+2≤5*d by omega)
    nlinarith
  have bound:=Nat.le_of_mul_le_mul_left upgrade pos
  calc
    _ ≤ d*(M.card+C.card):=Nat.mul_le_mul_left d cards
    _ = d*M.card+d*C.card:=Nat.mul_add ..
    _ ≤ 2*volume H+1000000*volume H:=Nat.add_le_add mass bound
    _ = _:=by omega

end
end DequeSplay.Relaxed.Trace.Summable
