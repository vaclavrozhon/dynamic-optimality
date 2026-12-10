import Geometry.LookLinear
import Geometry.LookHistory

/-! Linear true historical mark count for arbitrary mixtures of deque
updates and endpoint searches, with no charge or preparation premise. -/
namespace DequeLooks
open DequeGeometry DequeHeights

/-- The result counts all the geometric points of the given execution
directly, starting at any valid geometric boundary. -/
theorem endpoint_look_points {q : Bool} {H : History} {n : Nat} {xs : List Int}
    {w : List (Action × Int)} (run : Execution q H n xs w) (D : Dictionary H n xs) :
    ∃ ps : List (Nat × Int), ps.Nodup ∧
      ps.length≤lookCoefficient*xs.length+(9*lookCoefficient+8)*w.length ∧
      ∀j z,(j,z)∈ps ↔ n≤j ∧ j<n+w.length ∧ H.mark z j := by
  obtain ⟨valid,ps,nd,fee,exactly⟩ := run.points D
  have bound := endpoint_look_cost _ _ valid
  exact ⟨ps,nd,by simpa [fee] using bound,exactly⟩

/-- Supply only a prescribed labeled BST and legal keyed six-action
word. The result constructs its precise initial Cartesian geometry and
the subsequent actual endpoint touches. -/
theorem endpoint_looks_from_tree (q : Bool) (t : SearchTree) (order : t.Ordered)
    {w : List (Action × Int)} (word : Input t.inorder w) :
    ∃ G : History, ∃ ps : List (Nat × Int), SamePast t.height t.initialHistory G ∧
      Execution q G t.height t.inorder w ∧
      build (t.inorder.map (value G t.height))=t.cartesian t.height ∧ ps.Nodup ∧
      ps.length≤lookCoefficient*t.inorder.length+(9*lookCoefficient+8)*w.length ∧
      ∀j z,(j,z)∈ps ↔ t.height≤j ∧ j<t.height+w.length ∧ G.mark z j := by
  obtain ⟨G,ps,past,run,nd,fee,exactly⟩ := points_of_local look_local q t order word
  have profile : value G t.height = value t.initialHistory t.height := funext (fun x=>
    congrArg (fun n : Nat => (n : Int)) (past.latest_eq x).symm)
  exact ⟨G,ps,past,run,by rw [profile,t.initial_cartesian order],nd,fee,exactly⟩

end DequeLooks
