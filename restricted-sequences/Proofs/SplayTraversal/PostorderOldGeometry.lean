import SplayTraversal.PostorderGuard
import SplayTraversal.MixedChildSpine
import SplayLaminar.Fresh
import SplayTraversal.Lifetime

/-! A past pivot's untouched opposite child is a whole subtree containing
precisely those numerical names. The actual search suffix inside such a
subtree prices the entire old lower portion of a postorder row. -/
namespace SplayTraversal.Physical.Postorder
open SplayTree BinaryTree SplayOrdinary SplayLaminar.Preorder Mixed Finset
noncomputable section
variable {n: Nat} {T: BinaryTree Nat} {w: Fin n→Nat}

private theorem original_key {i: Fin (n+1)} {y: Nat} (seen: y∈splaySeq T w i) : y∈T :=
  mem_iff_mem_toKeyList.2 ((seq_keys T w i) ▸ mem_iff_mem_toKeyList.1 seen)

theorem below_at (bst: T.IsBST) (has: ∀i,w i∈T) {d i: Fin n} (di: d < i)
    (idle: ∀j: Fin n,d < j→j < i→w d < w j) : 
    ∃B,WholeSubtree B (state T w i) ∧ (∀y∈state T w i,y < w d ↔ y∈B) := by
  have pre:=seq_bst bst w d.castSucc
  have own:=seq_member (has d) w d.castSucc
  obtain ⟨L,R,shape⟩:=splay_root_of_contains' (state T w d) (w d) pre own
  have post:=IsBST_splay (state T w d) (w d) pre
  rw [shape] at post
  have start: WholeSubtree L (splaySeq T w d.succ):=by
    rw [splaySeq_succ];change WholeSubtree L (splay (state T w d) (w d));rw [shape];exact .left .root
  have run:=seq_frozen w bst has d.succ i.castSucc di start (fun j dj ji jl=>
    (idle j dj ji).asymm (lt_of_IsBST_left _ _ _ post jl))
  refine ⟨L,run,fun y ym=>⟨fun low=>?_,lt_of_IsBST_left _ _ _ post⟩⟩
  have old:=seq_member (original_key ym) w d.succ
  rw [splaySeq_succ] at old
  change y∈splay (state T w d) (w d) at old
  rw [shape] at old
  rcases mem_node_iff.1 old with eq|inL|inR
  · omega
  · exact inL
  · have hi:=gt_of_IsBST_right _ _ _ post inR;omega

private theorem above_at (bst: T.IsBST) (has: ∀i,w i∈T) {d i: Fin n} (di: d < i)
    (idle: ∀j: Fin n,d < j→j < i→w j < w d) : 
    ∃B,WholeSubtree B (state T w i) ∧ (∀y∈state T w i,w d < y ↔ y∈B) := by
  have pre:=seq_bst bst w d.castSucc
  have own:=seq_member (has d) w d.castSucc
  obtain ⟨L,R,shape⟩:=splay_root_of_contains' (state T w d) (w d) pre own
  have post:=IsBST_splay (state T w d) (w d) pre
  rw [shape] at post
  have start: WholeSubtree R (splaySeq T w d.succ):=by
    rw [splaySeq_succ];change WholeSubtree R (splay (state T w d) (w d));rw [shape];exact .right .root
  have run:=seq_frozen w bst has d.succ i.castSucc di start (fun j dj ji jr=>
    (idle j dj ji).asymm (gt_of_IsBST_right _ _ _ post jr))
  refine ⟨R,run,fun y ym=>⟨fun high=>?_,gt_of_IsBST_right _ _ _ post⟩⟩
  have old:=seq_member (original_key ym) w d.succ
  rw [splaySeq_succ] at old
  change y∈splay (state T w d) (w d) at old
  rw [shape] at old
  rcases mem_node_iff.1 old with eq|inL|inR
  · omega
  · have lo:=lt_of_IsBST_left _ _ _ post inL;omega
  · exact inR

theorem lower_barrier (bst: T.IsBST) (has: ∀i,w i∈T) {d i: Fin n} (di: d < i)
    (idle: ∀j: Fin n,d < j→j < i→w d < w j) (now: w d < w i) {y: Nat}
    (seen: y∈path T w i) : w d≤y := by
  obtain ⟨B,sub,names⟩:=below_at bst has di idle
  have own:=seq_member (has i) w i.castSucc
  by_contra! low
  exact no_hit_whole (seq_bst bst w i.castSucc) own sub
    (fun m=>now.asymm ((names _ own).2 m)) ((names _ (visited_mem seen)).1 low) seen

theorem via_subtree {U B: BinaryTree Nat} {x: Nat} (sub: WholeSubtree B U) (bst: U.IsBST)
    (hit: x∈B) : ∃prior: List Nat, visited U x=prior++visited B x ∧ ∀y∈prior,y∉B := by
  induction sub with
  | root=>exact ⟨[],rfl,by simp⟩
  | @left k L R sm ih=>
    have dir:=lt_of_IsBST_left _ _ _ bst (sm.key_mem hit)
    obtain ⟨xs,eq,off⟩:=ih (IsBST_left_of_IsBST bst)
    refine ⟨k::xs,by simp [visited,dir,dir.ne,eq],?_⟩
    intro y ym
    rcases List.mem_cons.1 ym with rfl|tail
    · exact fun yes=>(lt_irrefl _) (lt_of_IsBST_left _ _ _ bst (sm.key_mem yes))
    · exact off _ tail
  | @right k L R sm ih=>
    have dir:=gt_of_IsBST_right _ _ _ bst (sm.key_mem hit)
    obtain ⟨xs,eq,off⟩:=ih (IsBST_right_of_IsBST bst)
    refine ⟨k::xs,by simp [visited,dir.not_gt,dir.ne',eq],?_⟩
    intro y ym
    rcases List.mem_cons.1 ym with rfl|tail
    · exact fun yes=>(lt_irrefl _) (gt_of_IsBST_right _ _ _ bst (sm.key_mem yes))
    · exact off _ tail

private theorem max_route (U: BinaryTree Nat) (bst: U.IsBST) (x: Nat) (highest: ∀y∈U,y≤x): 
    (visited U x).Pairwise (· < ·) := by
  induction U with
  | nil=>simp [visited]
  | node k l r _ rec=>
    have kle:=highest k .here
    rcases kle.eq_or_lt with eq|lt
    · subst k;simp [visited]
    · simpa [visited,lt.ne',lt.not_gt] using
        (List.pairwise_cons.mpr ⟨fun z m=>gt_of_IsBST_right _ _ _ bst (visited_mem m),
          rec (IsBST_right_of_IsBST bst) (fun z m=>highest z (.right m))⟩ : 
          (k::visited r x).Pairwise (· < ·))

theorem record_segment (bst: T.IsBST) (has: ∀i,w i∈T) {m i: Fin n} (mi: m < i)
    (idle: ∀j: Fin n,m < j→j < i→w j < w m) (rec: w m < w i) : 
    ((path T w i).filter (fun y=>decide (y≤w m))) <:+: path T w i := by
  obtain ⟨B,whole,which⟩:=above_at bst has mi idle
  have own:=seq_member (has i) w i.castSucc
  obtain ⟨pre,eq,off⟩:=via_subtree whole (seq_bst bst w i.castSucc) ((which _ own).1 rec)
  change (visited _ _).filter _ <:+: visited _ _
  rw [eq,List.filter_append]
  have a: pre.filter (fun y=>decide (y≤w m))=pre:=List.filter_eq_self.2 (by
    intro y ym;apply decide_eq_true;apply le_of_not_gt;intro high
    exact off y ym ((which _ (visited_mem (eq ▸ List.mem_append_left _ ym))).1 high))
  have b: (visited B (w i)).filter (fun y=>decide (y≤w m))=[]:=List.filter_eq_nil_iff.2 (by
    intro y ym
    have inside:=visited_mem ym
    have high:=(which _ (whole.key_mem inside)).2 inside
    simp [Nat.not_le_of_gt high])
  rw [a,b,List.append_nil]
  exact ⟨[],visited B (w i),rfl⟩

theorem predecessor_segment (bst: T.IsBST) (has: ∀i,w i∈T) {p i: Fin n} (pi: p < i)
    (next: w p=w i+1) (idle: ∀j: Fin n,p < j→j < i→w p < w j) {M: Nat} (before: M < w i) : 
    ((path T w i).filter (fun y=>decide (y≤M))) <:+: path T w i := by
  obtain ⟨B,whole,which⟩:=below_at bst has pi idle
  have own:=seq_member (has i) w i.castSucc
  obtain ⟨pre,eq,off⟩:=via_subtree whole (seq_bst bst w i.castSucc) ((which _ own).1 (by omega))
  have old: ∀y∈B,y≤w i:=by
    intro y ym;have :=(which _ (whole.key_mem ym)).2 ym;omega
  have monotonic:=max_route B (subtree_bst (seq_bst bst w i.castSucc) whole) (w i) old
  have ff: pre.filter (fun y=>decide (y≤M))=[]:=List.filter_eq_nil_iff.2 (by
    intro y ym
    have notBelow: ¬y < w p:=fun low=>off y ym ((which _ (visited_mem (eq ▸ List.mem_append_left _ ym))).1 low)
    have notOld: ¬y≤M:=by omega
    simp [notOld])
  change (visited _ _).filter _ <:+: visited _ _
  rw [eq,List.filter_append,ff,List.nil_append]
  obtain ⟨tail,h⟩:=filter_prefix _ (fun y=>decide (y≤M))
    (monotonic.imp (fun {a b} ab hb=>decide_eq_true (ab.le.trans (of_decide_eq_true hb))))
  exact ⟨pre,tail,by rw [List.append_assoc,h]⟩

end
end SplayTraversal.Physical.Postorder
#print axioms SplayTraversal.Physical.Postorder.predecessor_segment
