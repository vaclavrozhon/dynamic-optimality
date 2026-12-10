import Mathlib
import Splay.SyntheticRows

/-! Count the true lag of every persistent genuine receipt. A lag occurrence
is an earlier physically observed donor row strictly between the target's
own stamp and the later acquisition. The global sum uses only actual pop
rows; rotation and admission rows may have a long path but charge zero. -/
namespace DequeSplay
open Forest
namespace Trace

abbrev PairCode := Σ _t : ℕ, ℕ × ℕ

def Receipt.pairCode {H : Trace} (e : H.Receipt) : PairCode :=
  ⟨e.acquire,(e.donor,e.target)⟩

theorem Receipt.pairCode_inj (H : Trace) : Function.Injective (@Receipt.pairCode H) := by
  intro a b eq
  have ac : a.acquire=b.acquire := congrArg Sigma.fst eq
  have pr : (a.donor,a.target)=(b.donor,b.target) := congrArg (fun v : PairCode => v.2) eq
  have dt := H.tag_unique a.tagOnCapture (by simpa only [ac,(Prod.mk.inj pr).2] using b.tagOnCapture)
  cases a; cases b
  simp_all

def pairPool (H : Trace) := (Finset.range H.n).sigma (fun t => (H.pairs t).toFinset)

theorem Receipt.in_pool {H : Trace} (e : H.Receipt) : e.pairCode∈H.pairPool := by
  exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (lt_trans e.before e.valid),
    List.mem_toFinset.mpr e.pair⟩

/-- All possible receipts are genuine captured pairs; their date is forced
by the true tag. No initial maximum name or range on arbitrary future
times is required. -/
noncomputable instance receiptFinite (H : Trace) : Fintype H.Receipt := by
  classical
  let embed (e : H.Receipt) : ↥H.pairPool := ⟨e.pairCode,e.in_pool⟩
  exact Fintype.ofInjective embed (fun a b eq => Receipt.pairCode_inj H (congrArg Subtype.val eq))

noncomputable def Receipt.lagRows {H : Trace} (e : H.Receipt) : Finset ℕ := by
  classical
  exact (Finset.range H.n).filter (fun u => e.date<u ∧ u<e.acquire ∧ ∃ z,H.Capture u e.donor z)

noncomputable def Receipt.trueLag {H : Trace} (e : H.Receipt) := e.lagRows.card

theorem Receipt.lagRows_iff {H : Trace} (e : H.Receipt) {u : ℕ} :
    u∈e.lagRows ↔ u<H.n ∧ e.date<u ∧ u<e.acquire ∧ ∃z,H.Capture u e.donor z := by
  classical
  simp [Receipt.lagRows,Finset.mem_filter]

/-- Filtering any strictly acquisition-ordered physical row, including the
full persistent-child list, is dominated by the earlier genuine donor dates. -/
theorem Receipt.row_lag_le {H : Trace} (e : H.Receipt) (row : List H.Receipt)
    (owner : ∀ a∈row,a.donor=e.donor)
    (order : row.Pairwise (fun x y=>x.acquire<y.acquire)) :
    (row.filter (fun a=>decide (e.date<a.acquire ∧ a.acquire<e.acquire))).length ≤ e.trueLag := by
  classical
  let keep := row.filter (fun a=>decide (e.date<a.acquire ∧ a.acquire<e.acquire))
  have sorted := order.filter (fun a=>decide (e.date<a.acquire ∧ a.acquire<e.acquire))
  have unique : (keep.map Receipt.acquire).Nodup := List.pairwise_map.mpr
    (sorted.imp (fun lt=>Nat.ne_of_lt lt))
  have subset : (keep.map Receipt.acquire).toFinset ⊆ e.lagRows := by
    intro u hu
    obtain ⟨a,am,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    obtain ⟨ar,test⟩ := List.mem_filter.mp am
    have ⟨date,last⟩ := of_decide_eq_true test
    exact e.lagRows_iff.mpr ⟨lt_trans a.before a.valid,date,last,a.target,(owner a ar) ▸ a.pair⟩
  have bill := Finset.card_le_card subset
  rw [List.toFinset_card_of_nodup unique,List.length_map] at bill
  exact bill

theorem paths_at_pair_rows (H : Trace) (u : ℕ) (occurs : H.pairs u ≠ []) :
    (H.atTime u).roots.length ≤ 2*(H.pairs u).length+2 := by
  cases op : H.op u <;> cases st : H.atTime u <;>
    simp [pairs,op,st,Forest.roots] at occurs ⊢
  case pop.cons s x cs rs =>
    rw [Forest.links_length]
    omega

/-- Uniform first-moment theorem with the finite single-cut tariff as its
two inputs. At fixed u,t the map sends every billed receipt to its own
literal pair on t, hence distinct receipts pay distinct positions. -/
theorem true_lag_moment_of_snapshots (H : Trace) (receipts : Finset H.Receipt)
    (pairsAtCut : ℕ → ℕ → List (ℕ × ℕ)) (B : ℕ)
    (visible : ∀e∈receipts, ∀ u∈e.lagRows, (e.donor,e.target)∈pairsAtCut u e.acquire)
    (tariff : ∀u<H.n,H.pairs u ≠ [] →
      ((List.range H.n).map (fun t=>(pairsAtCut u t).length)).sum ≤ B*(H.atTime u).roots.length) :
    (∑ e∈receipts,e.trueLag) ≤ (2*B)*(H.cost+H.n) := by
  classical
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
  have per (u : ℕ) (hu : u∈rows) : (used u).card ≤ B*(2*(H.pairs u).length+2) := by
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
      have tar := tariff u (Finset.mem_range.mp hu) has
      have identical : (∑t∈rows,(pairsAtCut u t).length) =
          ((List.range H.n).map (fun t=>(pairsAtCut u t).length)).sum := by
        simpa only [natRange] using List.sum_toFinset (fun t=>(pairsAtCut u t).length) (List.nodup_range (n := H.n))
      rw [← identical] at tar
      exact injection.trans (atoms.trans (tar.trans (Nat.mul_le_mul_left B (paths_at_pair_rows H u has))))
    · simp [Finset.not_nonempty_iff_eq_empty.mp ne]
  have all := Finset.sum_le_sum per
  rw [← Finset.mul_sum] at all
  have exactCost : (∑t∈rows,(H.pairs t).length)=H.cost := by
    simpa only [natRange,cost] using List.sum_toFinset (fun t=>(H.pairs t).length) (List.nodup_range (n := H.n))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,exactCost] at all
  simpa [mass,rows,Finset.sum_const,nsmul_eq_mul,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,
    Nat.mul_left_comm] using all

end Trace
end DequeSplay
