import Splay.CohortRelease
import Splay.CohortBudgetLedger

/-! The first departure of a resident is a genuine internal durable pair, an
end of a physical pairing row, or an individual promotion. The proof works
unchanged over intervals in which the same block is repeatedly parked. -/
namespace DequeSplay.Cohort
open Forest CohortBudget

theorem consecutive_adj (xs : List Nat) : consecutive xs=adj xs := by
  induction xs using adj.induct <;> simp_all [consecutive,adj]

theorem adj_members {xs : List Nat} {x y : Nat} (m : (x,y)∈adj xs) : x∈xs ∧ y∈xs := by
  induction xs using adj.induct with
  | case1 | case2 => simp [adj] at m
  | case3 a b tail ih =>
    rcases List.mem_cons.mp m with eq|m
    · simp_all
    · obtain ⟨hx,hy⟩ := ih m
      exact ⟨List.mem_cons_of_mem _ hx,List.mem_cons_of_mem _ hy⟩

theorem physical_matching {H : Trace} {t} (v : t<H.n) (pop : H.op t=.pop t) :
    matchRow false (H.atTime t).roots=H.pairs t := by
  have st := H.step t v
  rw [pop] at st
  obtain ⟨_,K,rs,a,_⟩ := st.next_pop
  simp [Trace.pairs,pop,a,roots,matchRow,match_real]

def Least (xs : List Nat) (y : Nat) := y∈xs ∧ ∀z∈xs, y≤z

def Greatest (xs : List Nat) (y : Nat) := y∈xs ∧ ∀z∈xs, z≤y

theorem least_unique {xs : List Nat} {x y : Nat} (l : Least xs x) (r : Least xs y) : x=y :=
  Nat.le_antisymm (l.2 _ r.1) (r.2 _ l.1)
theorem greatest_unique {xs : List Nat} {x y : Nat} (l : Greatest xs x) (r : Greatest xs y) : x=y :=
  Nat.le_antisymm (r.2 _ l.1) (l.2 _ r.1)

theorem trimHead_least {xs : List Nat} {b : Bool} {y : Nat} (m : y∈trimHead b xs)
    (sorted : xs.Pairwise (·<·)) : Least xs y := by
  cases xs with
  | nil => cases b <;> simp [trimHead] at m
  | cons x xs =>
    cases b <;> simp [trimHead] at m
    subst y
    exact ⟨List.mem_cons_self,fun z h=>by rcases List.mem_cons.mp h with rfl|h <;>
      first | exact Nat.le_refl _ | exact Nat.le_of_lt ((List.pairwise_cons.mp sorted).1 _ h)⟩

/-- Both endpoints of the newly durable pair are adjacent inside the
same still-resident list on that actual date. -/
def Internal (H : Trace) (t : Nat) (xs : List Nat) (y : Nat) : Prop :=
  ∃x, (x,y)∈adj xs ∧ ∃e : H.Receipt,e.donor=x ∧ e.target=y ∧ e.acquire=t

namespace Follow
variable {H : Trace} {s : Nat} {seed : List Nat}

/-- This covers the first-ever loss of a name; every retirement within a
singleton tail also satisfies the statement (and can be charged just once). -/
theorem loss_cases (F : Follow H s seed) {t y} (start : s≤t) (v : t<H.n)
    (old : y∈F.members t) (lost : y∉F.members (t+1)) :
    H.op t=.shift y ∨
      Active H t (F.members t) ∧
      (Least (F.members t) y ∨ Greatest (F.members t) y ∨ Internal H t (F.members t) y) := by
  classical
  have mv := F.next t start v
  generalize xx : F.members t=xs at mv old ⊢
  generalize yy : F.members (t+1)=ys at mv lost
  have sorted := (F.placed t start (by omega)).sorted (H.ordered t (by omega))
  rw [xx] at sorted
  cases mv with
  | quiet a no sleep => exact False.elim (lost old)
  | steal ys z eq =>
    have member : y∈ys ∨ y=z := by simpa using old
    exact .inl (member.resolve_left lost ▸ eq)
  | round pre xs post pop path =>
    have active : Active H t xs := ⟨pop,y,old,by rw [path]; simp [old]⟩
    refine .inr ⟨active,?_⟩
    rcases alive_or_first_or_loss (advance false pre) xs old with kept|head|⟨x,m⟩
    · exact False.elim (lost kept)
    · exact .inl (trimHead_least head sorted)
    · by_cases terminal : ∀z∈xs,z≤y
      · exact .inr (.inl ⟨old,terminal⟩)
      push Not at terminal
      obtain ⟨z,zmem,big⟩ := terminal
      have adjM : (x,y)∈adj xs := by
        rw [←consecutive_adj]
        exact (match_adj _ _).subset m
      have pair : H.Capture t x y := by
        change (x,y)∈H.pairs t
        rw [←physical_matching v pop,path]
        exact (match_infix false pre xs post).subset m
      have zr : z∈(H.atTime t).roots := by rw [path]; simp [zmem]
      exact .inr (.inr ⟨x,adjM,H.guarded_receipt v pair big zr⟩)

theorem seed_exits (F : Follow H s seed) (sH : s≤H.n) {y} (init : y∈seed) :
    ∃t,s≤t ∧ t<H.n ∧ y∈F.members t ∧ y∉F.members (t+1) := by
  classical
  have yes : y∈F.members s := by rw [F.initial]; exact init
  have gone : y∉F.members H.n := by
    intro m
    have endLive := (F.placed H.n sH le_rfl).alive m
    simp [H.finish,labels] at endLive
  by_contra! none
  have every : ∀j, s≤j → j≤H.n → y∈F.members j := by
    intro j sj jH
    exact interval_induction (P:=fun t=>y∈F.members t) sj yes
      (fun t lo hi h=>none t lo (by omega) h)
  exact gone (every _ sH le_rfl)

end Follow
end DequeSplay.Cohort
