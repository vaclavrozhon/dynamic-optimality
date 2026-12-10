import Geometry.GreedyStaticContraction
import Geometry.GreedyStaticTree

/-! An actual pruned starting BST. Retained keys have exactly their
original depths. Initial height offsets can be translated with every date. -/
namespace DequeGeometry.SearchTree
open GreedyStatic
noncomputable section

def prune : SearchTree→List Int→SearchTree
  | .empty,_=>.empty
  | .node l k r,qs=>if qs=[] then .empty else
      .node (l.prune (qs.filter (fun x=>decide (x<k)))) k (r.prune (qs.filter (fun x=>decide (k<x))))

theorem prune_sublist (t : SearchTree) (qs : List Int) : (t.prune qs).inorder.Sublist t.inorder := by
  induction t generalizing qs with
  | empty=>exact .refl _
  | node l k r il ir=>
    by_cases e : qs=[]
    · simp [prune,e,inorder]
    · simp only [prune,ite_eq_right e,inorder]
      exact (il _).append ((ir _).cons_cons k)

theorem prune_ordered (t : SearchTree) (order : t.Ordered) (qs : List Int) : (t.prune qs).Ordered :=
  order.sublist (t.prune_sublist qs)

theorem prune_mem (t : SearchTree) (qs : List Int) (y : Int) :
    y∈(t.prune qs).inorder ↔ ∃x,x∈qs ∧ y∈t.searchPath x := by
  induction t generalizing qs with
  | empty=>simp [prune,inorder,searchPath]
  | node l k r il ir=>
    cases qs with
    | nil=>simp [prune,inorder]
    | cons a qs=>
      let Q:=a::qs
      have ne : Q≠[]:=by simp [Q]
      change y∈((node l k r).prune Q).inorder ↔ ∃x,x∈Q ∧ y∈(node l k r).searchPath x
      simp only [prune,ite_eq_right ne,inorder,List.mem_append,List.mem_cons,il,ir,
        List.mem_filter,decide_eq_true_eq]
      change ((∃x,(x∈Q ∧ x<k) ∧ y∈l.searchPath x) ∨
        y=k ∨ (∃x,(x∈Q ∧ k<x) ∧ y∈r.searchPath x)) ↔ ∃x,x∈Q ∧ y∈(node l k r).searchPath x
      constructor
      · rintro (⟨x,⟨m,lt⟩,i⟩|eq|⟨x,⟨m,lt⟩,i⟩)
        · exact ⟨x,m,List.mem_cons_of_mem _ (by simpa [Int.ne_of_lt lt,lt] using i)⟩
        · exact ⟨a,List.mem_cons_self,by simp [searchPath,eq]⟩
        · have neq : x≠k:=by omega
          have no : ¬x<k:=by omega
          exact ⟨x,m,List.mem_cons_of_mem _ (by simpa [neq,no] using i)⟩
      · rintro ⟨x,m,px⟩
        rcases List.mem_cons.mp px with head|tail
        · exact .inr (.inl head)
        by_cases eq : x=k
        · simp [eq] at tail
        by_cases lt : x<k
        · exact .inl ⟨x,⟨m,lt⟩,by simpa [eq,lt] using tail⟩
        · exact .inr (.inr ⟨x,⟨m,by omega⟩,by simpa [eq,lt] using tail⟩)

theorem prune_depth (t : SearchTree) (order : t.Ordered) (qs : List Int) (y : Int)
    (survives : y∈(t.prune qs).inorder) : (t.prune qs).depth y=t.depth y := by
  induction t generalizing qs with
  | empty=>rfl
  | node l k r il ir=>
    by_cases e : qs=[]
    · simp [prune,inorder,e] at survives
    simp only [prune,ite_eq_right e,inorder,List.mem_append,List.mem_cons] at survives
    simp only [prune,ite_eq_right e,depth]
    have A:=List.pairwise_append.mp order
    have B:=List.pairwise_cons.mp A.2.1
    rcases survives with left|rfl|right
    · have yl:=A.2.2 y ((l.prune_sublist _).subset left) k (by simp)
      simp only [Int.ne_of_lt yl,ite_false,yl,ite_true]
      rw [il A.1 _ left]
    · simp
    · have yr:=B.1 y ((r.prune_sublist _).subset right)
      have ne : y≠k:=by omega
      have no : ¬y<k:=by omega
      simp only [ne,no,ite_false]
      rw [ir B.2 _ right]

theorem native_contraction (t : SearchTree) (order : t.Ordered) (base : Int)
    (w : Nat→Int) (n : Nat) (legal : ∀i,i<n→w i∈t.inorder) (s : Nat) (sn : s≤n) :
    let T:=t.prune ((List.range n).map w)
    let D:=fun z=>z∈t.inorder
    let K:=fun z=>z∈T.inorder
    (∀z,K z→heights D (t.top base) base w s z=heights K (T.top base) base w s z) ∧
    (s<n→∀z,Mark D (heights D (t.top base) base w s) (w s) z ↔
       Mark K (heights K (T.top base) base w s) (w s) z) := by
  let qs:=(List.range n).map w
  apply exact_contraction (fun z _=>by unfold top;omega) (fun z m=>(t.prune_sublist qs).subset m)
    (fun z m=>by unfold top; rw [t.prune_depth order qs z m]) _ s sn
  intro i it z hit
  exact (t.prune_mem qs z).mpr ⟨w i,List.mem_map.mpr ⟨i,List.mem_range.mpr it,rfl⟩,
    (t.mark_iff_path order base _ _ (legal i it)).mp hit⟩

end
end DequeGeometry.SearchTree

namespace DequeGeometry.GreedyStatic
noncomputable section
theorem mark_translate (D : Keys) (h : Profile) (c x y : Int) :
    Mark D (fun z=>h z+c) x y ↔ Mark D h x y := by simp [Mark]

theorem heights_translate (D : Keys) (h : Profile) (s c : Int) (w : Nat→Int) (t : Nat) :
    ∀z,heights D (fun y=>h y+c) (s+c) w t z=heights D h s w t z+c := by
  classical
  induction t with
  | zero=>exact fun _=>rfl
  | succ t ih=>
    intro z
    have profiles:=funext ih
    have rows : Mark D (heights D (fun y=>h y+c) (s+c) w t) (w t) z ↔ Mark D (heights D h s w t) (w t) z :=by
      rw [profiles];exact mark_translate D _ c (w t) z
    change (if Mark D (heights D (fun y=>h y+c) (s+c) w t) (w t) z then (s+c)+t+1 else heights D (fun y=>h y+c) (s+c) w t z) = (if Mark D (heights D h s w t) (w t) z then s+t+1 else heights D h s w t z)+c
    by_cases m : Mark D (heights D h s w t) (w t) z
    · rw [ite_eq_left (rows.mpr m),ite_eq_left m];omega
    · rw [ite_eq_right (fun r=>m (rows.mp r)),ite_eq_right m,ih]

end
end DequeGeometry.GreedyStatic
