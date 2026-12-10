import Splay.CohortResidency
import Splay.ActualLag

/-! The true older-name interval of a receipt, including its own release
incidence, is one physical consecutive run. Its length is paid by distinct
genuine acquisition dates in the actual donor row strictly after its FAR. -/
namespace DequeSplay.Cohort
open Forest
noncomputable section
open Classical

theorem splitIncreasing {α : Type} (key : α→Nat) (xs : List α)
    (sorted : xs.Pairwise (fun a b=>key a<key b)) (k : Nat) :
    xs = xs.filter (fun a=>decide (key a≤k)) ++ xs.filter (fun a=>decide (k<key a)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨low,rest⟩ := List.pairwise_cons.mp sorted
    by_cases accepted : key a≤k
    · simpa [accepted,Nat.not_lt_of_ge accepted] using congrArg (List.cons a) (ih rest)
    · have larger (x) (m : x∈xs) : k<key x := by have := low x m; omega
      have nil : xs.filter (fun x=>decide (key x≤k))=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro x m; simp [Nat.not_le_of_gt (larger x m)]
      have all : xs.filter (fun x=>decide (k<key x))=xs :=
        List.filter_eq_self.mpr (fun x m=>by simp [larger x m])
      simp [accepted,Nat.lt_of_not_ge accepted,nil,all]

def lagEntries {H : Trace} (e : H.Receipt) :=
  ((acquisitions H e.donor e.donor).filter (fun a=>decide (e.date<a.1))).filter
    (fun a=>decide (a.1≤e.acquire))

def lagNames {H : Trace} (e : H.Receipt) := (lagEntries e).map Prod.snd

theorem lagEntries_mem {H : Trace} (e : H.Receipt) {v y} :
    (v,y)∈lagEntries e ↔ (v,y)∈acquisitions H e.donor e.donor ∧ e.date<v ∧ v≤e.acquire := by
  simp [lagEntries,and_comm,and_assoc]

theorem lagContains {H : Trace} (e r : H.Receipt) (donor : r.donor=e.donor)
    (old : e.date<r.acquire) (before : r.acquire≤e.acquire) : r.target∈lagNames e := by
  apply List.mem_map.mpr
  exact ⟨(r.acquire,r.target),(lagEntries_mem e).mpr ⟨donor ▸ receipt_mem r,old,before⟩,rfl⟩

theorem physical_subrun {a : Forest} {xs pre mid post : List Nat} (loc : Place a xs)
    (eq : xs=pre++mid++post) : Place a mid := by
  cases loc with
  | active front back path => exact .active (front++pre) (post++back) (by rw [path,eq]; simp [List.append_assoc])
  | parked p K front back has path =>
    exact .parked p K (front++pre) (post++back) has (by rw [path,eq]; simp [List.append_assoc])

theorem lag_place {H : Trace} (e : H.Receipt) :
    Place (H.atTime (e.donor+1)) (lagNames e) := by
  have atD := (H.capture_path e.pair).interior (H.ordered _ (Nat.le_of_lt (Nat.lt_trans e.before e.valid)))
  have death := H.exact_death (Nat.le_of_lt (Nat.lt_trans e.before e.valid)) (root_mem atD.1)
  let A := acquisitions H e.donor e.donor
  let act := fun z : Nat×Nat=>decide (e.date<z.1)
  let rest := A.filter act
  have ord := chrono H e.donor e.donor (Nat.le_of_lt e.valid)
  have first := splitIncreasing Prod.fst A ord e.date
  have second := splitIncreasing Prod.fst rest (ord.filter act) e.acquire
  have both : A = A.filter (fun z=>decide (z.1≤e.date)) ++ lagEntries e ++
        rest.filter (fun z=>decide (e.acquire<z.1)) := by
    rw [List.append_assoc]
    exact first.trans (congrArg (A.filter (fun z=>decide (z.1≤e.date)) ++ ·) second)
  apply physical_subrun (released e.valid death.2) (pre:=(A.filter (fun z=>decide (z.1≤e.date))).map Prod.snd)
    (post:=(rest.filter (fun z=>decide (e.acquire<z.1))).map Prod.snd)
  exact (congrArg (List.map Prod.snd) both).trans (by simp [lagNames])

theorem lag_size {H : Trace} (e : H.Receipt) : (lagNames e).length≤1+e.trueLag := by
  let D := lagEntries e
  have sorted := ((chrono H e.donor e.donor (Nat.le_of_lt e.valid)).filter
    (fun z=>decide (e.date<z.1))).filter (fun z=>decide (z.1≤e.acquire))
  have unique : (D.map Prod.fst).Nodup := List.pairwise_map.mpr (sorted.imp (fun lt=>Nat.ne_of_lt lt))
  have contained : (D.map Prod.fst).toFinset ⊆ insert e.acquire e.lagRows := by
    intro t mt
    obtain ⟨⟨v,y⟩,seen,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mt)
    obtain ⟨orig,early,late⟩ := (lagEntries_mem e).mp seen
    obtain ⟨bound,pair,_⟩ := (acquisition_mem H).mp orig
    by_cases last : v=e.acquire
    · simp [last]
    · exact Finset.mem_insert_of_mem (e.lagRows_iff.mpr
        ⟨Nat.lt_trans bound e.valid,early,by omega,y,pair⟩)
  have le := (Finset.card_le_card contained).trans (Finset.card_insert_le ..)
  rw [List.toFinset_card_of_nodup unique,List.length_map] at le
  simpa [D,lagNames,Trace.Receipt.trueLag,Nat.add_comm] using le

end
end DequeSplay.Cohort
