import SplayTraversal.PostorderLowerTail
import SplayTraversal.MixedLedgerDefs

/-! The real lower shores of a descending subsequence, with higher
requests in each pause, agree with a single independent Splay history. -/
namespace SplayTraversal.Physical.Record
open SplayTree BinaryTree SplayOrdinary SplayLaminar.Preorder DequeSplay.StaticPath.Blocks Mixed
open Finset
noncomputable section
variable {n h:Nat} {w:Fin n→Nat} {T:BinaryTree Nat}

theorem lower_resident (bst:T.IsBST) (has:∀i,w i∈T) {p i:Fin n} (pi:p < i)
    (outside:∀j,p < j→j < i→w p≤w j) :
    LowerTail (w p) (state T w i) (leftSide (splaySeq T w p.succ)) := by
  have init:=fresh_lower_tail (state T w p) (seq_bst bst w _) (seq_member (has p) w _)
  rw [←splaySeq_succ] at init
  have exchange {q:Fin (n+1)} {y:Nat} (mem:y∈splaySeq T w q) (v:Fin (n+1)) : y∈splaySeq T w v := by
    apply seq_member _ w v
    exact mem_iff_mem_toKeyList.2 ((seq_keys T w q) ▸ mem_iff_mem_toKeyList.1 mem)
  exact ⟨seq_frozen w bst has p.succ i.castSucc pi init.whole (fun j pj ji jm=>
      (outside j pj ji).not_gt ((init.names _ (seq_member (has j) _ _)).2 jm)),
    fun y ym=>init.names y (exchange ym p.succ)⟩

/-- A batch starts from the true postoperative tree of its first record. -/
structure BatchRows (w:Fin n→Nat) (r:Fin n) (d:Fin h→Fin n) : Prop where
  first : ∀j,j.val=0→d j=r
  step : ∀ {j k},j.val+1=k.val → d j < d k ∧ w (d k)<w (d j) ∧
    ∀i,d j < i→i < d k→w (d j)≤w i

def miniature (T:BinaryTree Nat) (w:Fin n→Nat) (r:Fin n) := splaySeq T w r.succ

structure Compared (T:BinaryTree Nat) (w:Fin n→Nat) (r:Fin n) (d:Fin h→Fin n) (j:Fin h) : Prop where
  same : leftSide (splaySeq (miniature T w r) (w ∘ d) j.succ)=
      leftSide (splaySeq T w (d j).succ)
  lower_hit : 0 < j.val → ∀y, y < w (d j) → y∈path T w (d j) →
    y∈path (miniature T w r) (w ∘ d) j
  old_hit : ∀y,y < w (d j) → y∈path (miniature T w r) (w ∘ d) j → y∈path T w (d j)
  real_name : ∀y∈path (miniature T w r) (w ∘ d) j,y∈names T w
  upper_cap : ∀y∈path (miniature T w r) (w ∘ d) j,y≤w r

private theorem mirror_step {T U B D:BinaryTree Nat} {p x:Nat} (t:LowerTail p T B)
    (bT:T.IsBST) (has:x∈T) (bU:U.IsBST) (ui:U=.node p B D) (lt:x < p) :
    leftSide (splay U x)=leftSide (splay T x) ∧
      visited U x=p::visited B x ∧ (visited T x).filter (· < p)=visited B x := by
  subst U
  have xB: x∈B := (t.names _ has).1 lt
  have BB:=subtree_bst bT t.whole
  have low:leftSide (splay (.node p B D) x)=leftSide (splay B x) := by
    exact left_side_low (.node p .nil D) B (fun y ym=>by
      rcases mem_node_iff.1 ym with eq|none|large
      · simpa [eq] using lt
      · exact (not_mem_nil _ none).elim
      · exact lt.trans (gt_of_IsBST_right _ _ _ bU large)) BB xB
  exact ⟨low.trans (t.next_left bT has lt).symm,by simp [visited,lt.ne,lt],t.full_path bT has lt⟩

private theorem source_name (bst:T.IsBST) (has:∀i,w i∈T) (i:Fin n) : w i∈names T w := by
  apply mem_biUnion.2
  refine ⟨i,mem_univ _,List.mem_toFinset.2 ?_⟩
  change w i∈visited (splaySeq T w i.castSucc) (w i)
  rw [visited_native (seq_bst bst _ _) (seq_member (has i) _ _)]
  exact List.mem_append_right _ List.mem_cons_self

theorem batch_compare {r:Fin n} {d:Fin h→Fin n} (B:BatchRows w r d) (bst:T.IsBST)
    (has:∀i,w i∈T) (cap:∀j,w (d j)≤w r) (j:Fin h) : Compared T w r d j := by
  cases h with
  | zero => exact j.elim0
  | succ h =>
    have initbst: (miniature T w r).IsBST:=seq_bst bst _ _
    have initials:∀q,(w ∘ d) q∈miniature T w r:=fun q=>seq_member (has _) _ _
    induction j using Fin.inductionOn with
    | zero =>
      have de:=B.first 0 rfl
      obtain ⟨a,b,shape⟩:=splay_root_of_contains' (state T w r) (w r)
        (seq_bst bst w _) (seq_member (has r) w _)
      have ini:miniature T w r=.node (w r) a b:=by simpa only [miniature,splaySeq_succ] using shape
      have source:w (d 0)=w r:=congrArg w de
      have sim:path (miniature T w r) (w ∘ d) 0=[w r]:=by
        change visited (miniature T w r) (w (d 0))=_
        simp [ini,source,visited]
      constructor
      · change leftSide (splay (miniature T w r) (w (d 0)))=leftSide (splaySeq T w (d 0).succ)
        rw [de];change leftSide (splay (miniature T w r) (w r))=leftSide (miniature T w r)
        simp [ini,splay,descend_node_eq,splayUp]
      · intro pos;exact (Nat.lt_irrefl 0 pos).elim
      · intro y small hy
        rw [sim,List.mem_singleton] at hy
        omega
      · intro y hy;rw [sim,List.mem_singleton] at hy;exact hy ▸ source_name bst has r
      · intro y hy;rw [sim,List.mem_singleton] at hy;omega
    | succ k ih =>
      let j:=k.castSucc
      let v:=k.succ
      obtain ⟨order,less,out⟩:=B.step (j:=j) (k:=v) rfl
      have tail:=lower_resident bst has order out
      obtain ⟨a,b,shape⟩:=splay_root_of_contains' (state (miniature T w r) (w ∘ d) j)
        ((w ∘ d) j) (seq_bst initbst _ _) (seq_member (initials j) _ _)
      have next:state (miniature T w r) (w ∘ d) v=.node (w (d j)) a b:=by
        change splaySeq (miniature T w r) (w ∘ d) j.succ=_
        rw [splaySeq_succ];exact shape
      have same:=ih.same
      rw [splaySeq_succ] at same
      change leftSide (splay (state (miniature T w r) (w ∘ d) j) ((w ∘ d) j))=_ at same
      rw [shape] at same
      change a=_ at same
      rw [same] at next
      obtain ⟨side,simPath,truePath⟩:=mirror_step tail (seq_bst bst _ _) (seq_member (has _) _ _) (seq_bst initbst _ _) next less
      constructor
      · rw [splaySeq_succ,splaySeq_succ];exact side
      · intro _ y low see
        change y∈visited (splaySeq (miniature T w r) (w ∘ d) v.castSucc) (w (d v)); rw [simPath]
        apply List.mem_cons_of_mem
        rw [←truePath]
        exact List.mem_filter.2 ⟨see,by simpa using low.trans less⟩
      · intro y low seen
        change y∈visited (splaySeq (miniature T w r) (w ∘ d) v.castSucc) (w (d v)) at seen
        rw [simPath,List.mem_cons,←truePath] at seen
        exact (List.mem_filter.1 (seen.resolve_left (low.trans less).ne)).1
      · intro y seen
        change y∈visited (splaySeq (miniature T w r) (w ∘ d) v.castSucc) (w (d v)) at seen
        rw [simPath,List.mem_cons,←truePath] at seen
        rcases seen with eq|inside
        · exact eq ▸ source_name bst has (d j)
        · exact mem_biUnion.2 ⟨d v, mem_univ _,List.mem_toFinset.2 (List.mem_filter.1 inside).1⟩
      · intro y seen
        change y∈visited (splaySeq (miniature T w r) (w ∘ d) v.castSucc) (w (d v)) at seen
        rw [simPath,List.mem_cons] at seen
        rcases seen with eq|inside
        · exact eq ▸ cap j
        · have lt: y < w (d j):=(tail.names _ (tail.whole.key_mem (visited_mem inside))).2 (visited_mem inside)
          exact lt.le.trans (cap j)

end
end SplayTraversal.Physical.Record
#print axioms SplayTraversal.Physical.Record.batch_compare
