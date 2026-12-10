import SplayLaminar.RetainedColorCertified
import SplayLaminar.PublicForks

/-! An ancestor-closed retained tree inside an unchanged input subtree.
Lifting it to the root adds the unique ancestor path without adding a fork. -/
namespace SplayLaminar.Preorder.Retained
open BinaryTree SplayTree SplayOrdinary Finset Classical
open SplayTraversal.Public (occupied)
noncomputable section
abbrev Tree := BinaryTree Nat

def keys (b:Tree) := b.toKeyList.toFinset
def forksOf (b:Tree) := (SplayTraversal.Public.forks b).toFinset
@[simp] theorem keys_mem {b:Tree} {x:Nat} : x∈keys b ↔ x∈b := List.mem_toFinset.trans mem_iff_mem_toKeyList.symm

inductive Top : Tree → Tree → Prop
  | empty (t:Tree) : Top .nil t
  | grow {k:Nat} {a b l r:Tree} (left:Top a l) (right:Top b r) : Top (.node k a b) (.node k l r)

namespace Top
variable {U T:Tree}
theorem self (t:Tree) : Top t t := by induction t with | nil=>exact .empty _ | node _ _ _ l r=>exact .grow l r

theorem retains (sub:Top U T) {x:Nat} (mem:x∈U) : x∈T := by
  induction sub with
  | empty=>exact (not_mem_nil x mem).elim
  | grow _ _ left right=>
    rcases mem_node_iff.1 mem with eq|l|r
    · exact mem_node_iff.2 (.inl eq)
    · exact .left (left l)
    · exact .right (right r)

theorem trans {u t q:Tree} (h:Top u t) (g:Top t q) : Top u q := by
  induction g generalizing u with
  | empty=>cases h; exact .empty _
  | grow _ _ l r=>cases h with | empty=>exact .empty _ | grow lt rt=>exact .grow (l lt) (r rt)

private theorem keep_left {p:Nat} {a b l r:Tree} (bst:(BinaryTree.node p l r).IsBST) (rsub:Top b r)
    {x:Nat} (inside:x∈l) : x∈BinaryTree.node p a b ↔ x∈a := by
  have before:=lt_of_IsBST_left _ _ _ bst inside
  refine ⟨fun h=>?_,fun h=>.left h⟩
  rcases mem_node_iff.1 h with eq|yes|no
  · omega
  · exact yes
  · exact (lt_asymm before (gt_of_IsBST_right _ _ _ bst (rsub.retains no))).elim

private theorem keep_right {p:Nat} {a b l r:Tree} (bst:(BinaryTree.node p l r).IsBST) (lsub:Top a l)
    {x:Nat} (inside:x∈r) : x∈BinaryTree.node p a b ↔ x∈b := by
  have after:=gt_of_IsBST_right _ _ _ bst inside
  refine ⟨fun h=>?_,fun h=>.right h⟩
  rcases mem_node_iff.1 h with eq|no|yes
  · omega
  · exact (lt_asymm after (lt_of_IsBST_left _ _ _ bst (lsub.retains no))).elim
  · exact yes

theorem closed (h:Top U T) (bst:T.IsBST) :
    ∀q∈requests T,∀x∈U,x∈q.tree → q.key∈U := by
  induction h with
  | empty=>intro q qm x no;exact (not_mem_nil x no).elim
  | @grow p a b l r ls rs il ir=>
    intro q qm x xm inside
    rcases List.mem_cons.1 qm with eq|rest
    · subst q;exact .here
    · rcases List.mem_append.1 rest with left|right
      · have keep: x∈a := (keep_left bst rs ((request_branch left).key_mem inside)).1 xm
        exact .left (il (IsBST_left_of_IsBST bst) q left x keep inside)
      · have keep: x∈b := (keep_right bst ls ((request_branch right).key_mem inside)).1 xm
        exact .right (ir (IsBST_right_of_IsBST bst) q right x keep inside)

private theorem side_nonempty (b:Tree) : (∃x,x∈b) ↔ occupied b=true := by
  cases b with
  | nil=>simp [occupied]
  | node x l r=>exact ⟨fun _=>rfl,fun _=>⟨x,.here⟩⟩

private theorem split_congr {q:Request} {R D:Finset Nat} (agree:∀y∈q.tree,y∈R ↔ y∈D) : Execution.isFork R q ↔ Execution.isFork D q := by
  exact and_congr (agree q.key (request_key q)) (and_congr (exists_congr (fun x=>and_congr_left (fun own=>agree x (.left own))))
    (exists_congr (fun y=>and_congr_left (fun own=>agree y (.right own)))))

theorem forks_iff (h:Top U T) (bst:T.IsBST) {x:Nat} :
    x∈forksOf U ↔ ∃q∈requests T,Execution.isFork (keys U) q ∧ q.key=x := by
  induction h with
  | empty=>simp [forksOf,SplayTraversal.Public.forks,keys,BinaryTree.toKeyList,Execution.isFork]
  | @grow p a b l r ls rs il ir=>
    let root:Request:=⟨p,l,r⟩
    have own:Execution.isFork (keys (.node p a b)) root ↔ occupied a=true ∧ occupied b=true:=by
      have lHit:(∃x∈keys (.node p a b),x∈l)↔∃x,x∈a:=
        ⟨fun ⟨x,mem,inside⟩=>⟨x,(keep_left bst rs inside).1 (keys_mem.1 mem)⟩,fun ⟨x,mem⟩=>⟨x,keys_mem.2 (.left mem),ls.retains mem⟩⟩
      have rHit:(∃x∈keys (.node p a b),x∈r)↔∃x,x∈b:=
        ⟨fun ⟨x,mem,inside⟩=>⟨x,(keep_right bst ls inside).1 (keys_mem.1 mem)⟩,fun ⟨x,mem⟩=>⟨x,keys_mem.2 (.right mem),rs.retains mem⟩⟩
      exact ⟨fun h=>⟨(side_nonempty _).1 (lHit.1 h.2.1),(side_nonempty _).1 (rHit.1 h.2.2)⟩,
        fun ⟨al,br⟩=>⟨keys_mem.2 .here,lHit.2 ((side_nonempty _).2 al),rHit.2 ((side_nonempty _).2 br)⟩⟩
    have left (q:Request) (qm:q∈requests l):Execution.isFork (keys (.node p a b)) q ↔ Execution.isFork (keys a) q :=
      split_congr (fun y ym=> keys_mem.trans ((keep_left bst rs ((request_branch qm).key_mem ym)).trans keys_mem.symm))
    have right (q:Request) (qm:q∈requests r):Execution.isFork (keys (.node p a b)) q ↔ Execution.isFork (keys b) q :=
      split_congr (fun y ym=> keys_mem.trans ((keep_right bst ls ((request_branch qm).key_mem ym)).trans keys_mem.symm))
    have branches:x∈forksOf (.node p a b) ↔ (p=x ∧ occupied a=true ∧ occupied b=true) ∨ x∈forksOf a ∨ x∈forksOf b:=by
      cases aa:occupied a <;> cases bb:occupied b <;> simp [forksOf,SplayTraversal.Public.forks,aa,bb,eq_comm]
    rw [branches,il (IsBST_left_of_IsBST bst),ir (IsBST_right_of_IsBST bst)]
    constructor
    · rintro (⟨eq,cond⟩|⟨q,qm,split,eq⟩|⟨q,qm,split,eq⟩)
      · exact ⟨root,List.mem_cons_self,own.2 cond,eq⟩
      · exact ⟨q,List.mem_cons_of_mem _ (List.mem_append_left _ qm),(left q qm).2 split,eq⟩
      · exact ⟨q,List.mem_cons_of_mem _ (List.mem_append_right _ qm),(right q qm).2 split,eq⟩
    · rintro ⟨q,qm,split,eq⟩
      rcases List.mem_cons.1 qm with same|rest
      · subst q;exact .inl ⟨eq,own.1 split⟩
      · rcases List.mem_append.1 rest with lm|rm
        · exact .inr (.inl ⟨q,lm,(left q lm).1 split,eq⟩)
        · exact .inr (.inr ⟨q,rm,(right q rm).1 split,eq⟩)

theorem lifted {Q:Tree} (sub:WholeSubtree T Q) (bst:Q.IsBST) (h:Top U T) :
    ∃G:Tree,Top G Q ∧ forksOf G=forksOf U ∧ ∀x∈T,x∈G ↔ x∈U := by
  induction sub with
  | root=>exact ⟨U,h,rfl,fun _ _=>Iff.rfl⟩
  | @left p l r old ih=>
    obtain ⟨G,top,fork,agree⟩:=ih (IsBST_left_of_IsBST bst)
    exact ⟨.node p G .nil,.grow top (.empty _),by simpa [forksOf,SplayTraversal.Public.forks,occupied] using fork,
      fun x xm=>(keep_left bst (.empty r) (old.key_mem xm)).trans (agree x xm)⟩
  | @right p l r old ih=>
    obtain ⟨G,top,fork,agree⟩:=ih (IsBST_right_of_IsBST bst)
    exact ⟨.node p .nil G,.grow (.empty _) top,by simpa [forksOf,SplayTraversal.Public.forks,occupied] using fork,
      fun x xm=>(keep_right bst (.empty l) (old.key_mem xm)).trans (agree x xm)⟩
end Top

variable (H:Execution)
theorem native_closed {U:Tree} (h:Top U H.input) : H.Closed (keys U) :=
  fun q qm x xm inside=>keys_mem.2 (h.closed H.inputBST q qm x (keys_mem.1 xm) inside)

theorem native_forks {U:Tree} (h:Top U H.input) : H.forkNames (keys U)=forksOf U :=
  Finset.ext (fun x=>H.forkNames_iff.trans (h.forks_iff H.inputBST).symm)

#print axioms Top.lifted
#print axioms native_forks
end
end SplayLaminar.Preorder.Retained
