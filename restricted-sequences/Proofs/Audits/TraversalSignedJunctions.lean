import Audits.TraversalSignedGrid
namespace DequeSignedRows

theorem trim_bad_stop (pending : Bool) (a : Site) (xs : List Site) :
    badPairs pending a (xs++[rightEnd])=badPairs pending a xs := by
  induction xs generalizing pending a with
  | nil => simp [badPairs,unpaid,falling,rightEnd]
  | cons b xs ih =>
    simp only [List.cons_append,badPairs,ih]

def strictlyByRank (a b : Site) := a.rank<b.rank

private theorem first_minimum {a : Site} {xs : List Site} (ord : (a::xs).Pairwise strictlyByRank)
    {s : Site} (mem : s∈a::xs) : a.rank≤s.rank := by
  rcases List.mem_cons.mp mem with rfl|m
  · exact Nat.le_refl _
  · exact Nat.le_of_lt ((List.pairwise_cons.mp ord).1 s m)

theorem badPairs_spaced {a : Site} {xs : List Site} (pending : Bool)
    (ord : (a::xs).Pairwise strictlyByRank) :
    (badPairs pending a xs).Pairwise (fun e f=>e.2.rank<f.1.rank) := by
  induction xs generalizing a pending with
  | nil => simp [badPairs]
  | cons b xs ih =>
    have tail:=(List.pairwise_cons.mp ord).2
    have pairs:=ih (carry pending a b) tail
    by_cases selected:unpaid pending a b=true
    · simp only [badPairs,selected,ite_true,List.pairwise_cons]
      refine ⟨?_,pairs⟩
      intro f hf
      obtain ⟨edge,dirs,_⟩:=bad_is_inward hf
      have mf:=(step_sites edge).1
      rcases List.mem_cons.mp mf with eq|mem
      · have arrive:= (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp selected).1).2
        have left : f.1.rightward=true:=(Bool.and_eq_true_iff.mp dirs).1
        have right : b.rightward=false:=by simpa [falling] using (Bool.and_eq_true_iff.mp arrive).2
        rw [eq,right] at left;contradiction
      · exact (List.pairwise_cons.mp tail).1 _ mem
    · simpa [badPairs,selected] using pairs

theorem bad_pairs_endpoints {a : Site} {xs : List Site} (ord : (a::xs).Pairwise strictlyByRank)
    {p : Bool} {e : Site×Site} (mem : e∈badPairs p a xs) : e.1.rank<e.2.rank := by
  have edge:=(bad_is_inward mem).1
  induction xs generalizing a p with
  | nil => contradiction
  | cons b xs ih =>
    rcases List.mem_cons.mp edge with eq|tail
    · rw [eq];exact (List.pairwise_cons.mp ord).1 b (by simp)
    · have inTail:e∈badPairs (carry p a b) b xs := by
        by_cases m:unpaid p a b=true
        · rcases (show e=(a,b) ∨ _ from by simpa [badPairs,m] using mem) with eq|hm
          · have am:=(step_sites tail).1
            rw [eq] at am
            have wrong:=(List.pairwise_cons.mp ord).1 a am
            exact False.elim (Nat.lt_irrefl _ wrong)
          · exact hm
        · simpa [badPairs,m] using mem
      exact ih (List.pairwise_cons.mp ord).2 inTail tail

end DequeSignedRows
