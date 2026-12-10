import Geometry.LookProgram

/-! Assign every genuine look in a protected-gap phase to one private key
of its requested source. The counts are determined by matching backwards. -/
namespace DequeLooks

inductive Plan : List Nat → List Nat → List Action → Prop where
  | nil (l r : Nat) : Plan (List.replicate l 0) (List.replicate r 0) []
  | pushL {l r w q} : Plan (q::l) r w → Plan l r (.pushL::w)
  | pushR {l r w q} : Plan l (q::r) w → Plan l r (.pushR::w)
  | popL {l r w} : Plan l r w → Plan (0::l) r (.popL::w)
  | popR {l r w} : Plan l r w → Plan l (0::r) (.popR::w)
  | lookL {l r w q} : Plan (q::l) r w → Plan ((q+1)::l) r (.lookL::w)
  | lookR {l r w q} : Plan l (q::r) w → Plan l ((q+1)::r) (.lookR::w)

theorem Plan.quota {l r w} (p : Plan l r w) : l.sum+r.sum≤w.length := by
  induction p <;> simp at * <;> omega

/-- Sufficient population on both sides guarantees that every chosen query
source is really on the claimed side, independent of the input operations. -/
theorem reserve (w : List Action) (l r : Nat) (left : w.length≤l) (right : w.length≤r) :
    ∃ a b, a.length=l ∧ b.length=r ∧ Plan a b w := by
  induction w generalizing l r with
  | nil => exact ⟨_,_,List.length_replicate,List.length_replicate,.nil l r⟩
  | cons op w ih =>
    have lpos : 0<l := by simp at left; omega
    have rpos : 0<r := by simp at right; omega
    have ll : w.length≤l-1 := by simp at left; omega
    have rr : w.length≤r-1 := by simp at right; omega
    cases op with
    | pushL =>
      obtain ⟨a,b,ea,eb,tail⟩ := ih (l+1) r (by omega) (by omega)
      cases a with
      | nil => simp at ea
      | cons q a => exact ⟨a,b,by simpa using ea,eb,.pushL tail⟩
    | pushR =>
      obtain ⟨a,b,ea,eb,tail⟩ := ih l (r+1) (by omega) (by omega)
      cases b with
      | nil => simp at eb
      | cons q b => exact ⟨a,b,ea,by simpa using eb,.pushR tail⟩
    | popL =>
      obtain ⟨a,b,ea,eb,tail⟩ := ih (l-1) r ll (by omega)
      exact ⟨0::a,b,by simp [ea]; omega,eb,.popL tail⟩
    | popR =>
      obtain ⟨a,b,ea,eb,tail⟩ := ih l (r-1) (by omega) rr
      exact ⟨a,0::b,ea,by simp [eb]; omega,.popR tail⟩
    | lookL =>
      obtain ⟨a,b,ea,eb,tail⟩ := ih l r (by omega) (by omega)
      cases a with
      | nil => simp at ea; omega
      | cons q a => exact ⟨(q+1)::a,b,ea,eb,.lookL tail⟩
    | lookR =>
      obtain ⟨a,b,ea,eb,tail⟩ := ih l r (by omega) (by omega)
      cases b with
      | nil => simp at eb; omega
      | cons q b => exact ⟨a,(q+1)::b,ea,eb,.lookR tail⟩

end DequeLooks
