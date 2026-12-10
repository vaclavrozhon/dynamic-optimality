import SplayTraversal.FringeBadSet

namespace SplayTraversal.Fringe
open DequeSplay DequeSplay.StaticPath DequeSplay.RightCompiler
open BinaryTree SplayTree SplayTraversal.Physical

def eyes (t : Tree) := (rightSpine t).length+(leftSpine t).length
def sided (x lo : Nat) (t : Tree) := if x<lo then reverseTree t else t

@[simp] theorem eyes_sided (x lo : Nat) (t : Tree) : eyes (sided x lo t)=eyes t := by
  by_cases near:x<lo <;> simp [eyes,sided,near,add_comm]

theorem scene_match {x lo hi : Nat} (T : BinaryTree Nat) (bst : T.IsBST) (has : x∈T)
    (out : x<lo ∨ hi<x) (bounds : lo≤hi) :
    ∃m : Matching,m.before=sided x lo (clip lo hi T) ∧ m.after=sided x lo (clip lo hi (splay T x)) ∧
      tape m=frameTape lo hi (descend T x).2 ∧ contacts m=hitsIn lo hi T x := by
  rcases out with near|far
  · simpa [sided,near] using genuine_tape_left T bst has near bounds
  · simpa [sided,show ¬x<lo by omega] using genuine_tape_right T bst has far bounds

def singleKeys (m : Matching) := ((tape m).filter (fun a=>a.2==.single)).map Prod.fst

theorem mem_singleKeys {m : Matching} {y : Nat} : y∈singleKeys m ↔ (y,.single)∈tape m := by
  unfold singleKeys
  constructor
  · intro h
    obtain ⟨⟨k,r⟩,mem,eq⟩:=List.mem_map.mp h
    obtain ⟨seen,mode⟩:=List.mem_filter.mp mem
    change k=y at eq
    have eqr:r=.single := by simpa using mode
    rwa [←eq,←eqr]
  · intro h; exact List.mem_map.mpr ⟨(y,.single),List.mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem single_sublist (m : Matching) : (singleKeys m).Sublist (contacts m) := by
  rw [←tape_keys]
  exact List.filter_sublist.map _

theorem pair_count (m : Matching) : (contacts m).length=2*m.pairs+(singleKeys m).length := by
  induction m with
  | done t=>rfl
  | single a A m ih=>simp [singleKeys,tape,Matching.pairs,contacts] at ih ⊢;omega
  | pair a A b B m ih=>simp [singleKeys,tape,Matching.pairs,contacts] at ih ⊢;omega

theorem drops_length (m : Matching) : (rightSpine m.after).length+m.pairs=(rightSpine m.before).length := by
  induction m <;> simp_all [Matching.pairs,Matching.before,Matching.after,rightSpine] <;> omega

theorem stationary (m : Matching) (empty : contacts m=[]) : eyes m.after=eyes m.before := by
  cases m <;> simp [contacts] at empty ⊢; rfl

theorem releases_pairs (m : Matching) : eyes m.after+m.pairs≤eyes m.before+(if contacts m=[] then 0 else 1) := by
  by_cases empty:contacts m=[]
  · cases m <;> simp [contacts] at empty ⊢; rfl
  · have h:=drops_length m
    rw [ite_eq_right empty]
    unfold eyes
    rcases left_change m with eq|⟨_,_,eq⟩
    · rw [eq]; omega
    · rw [eq,List.length_cons]; omega

theorem hits_nodup {lo hi x : Nat} {T : BinaryTree Nat} (bst : T.IsBST) (out : x<lo ∨ hi<x)
    (bounds : lo≤hi) : (hitsIn lo hi T x).Nodup := by
  have ord:=spine_order (clip lo hi T) (clip_order lo hi T bst)
  rcases out with lt|gt
  · exact ((ord.1.sublist (prefix_from_left T bst lt bounds).sublist).imp (fun h=>Nat.ne_of_gt h))
  · exact ((ord.2.sublist (prefix_from_right T bst gt bounds).sublist).imp (fun h=>Nat.ne_of_lt h))

noncomputable def receiptKeys {m : Nat} (T : BinaryTree Nat) (w : Fin m→Nat) (i : Fin m) (lo hi : Nat) : Finset Nat := by
  classical exact (rowHits T w i lo hi).toFinset.filter (HistPartner w i (splaySeq T w i.castSucc))

noncomputable def reserve {m : Nat} (T : BinaryTree Nat) (w : Fin m→Nat) (t : Fin (m+1)) (lo hi : Nat) :=
  2*eyes (clip lo hi (splaySeq T w t))+(badSet T w t lo hi).card

/-- Five base units pay all physical nonhistorical errors on a positive
external row (with two more for the opposite-spine and double-account
adjustments). A row with no contact costs no units. -/
theorem single_row {m lo hi : Nat} {T : BinaryTree Nat} (w : Fin m→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T) (exhaustive : ∀q∈T,∃i,w i=q) (av : Avoid231 w)
    (distinct : Function.Injective w) (bounds : lo≤hi) (i : Fin m) (out : w i<lo ∨ hi<w i)
    (future : ∀y∈rowHits T w i lo hi,∃d : Fin m,i < d ∧ w d=y) :
    (rowHits T w i lo hi).length+reserve T w i.succ lo hi ≤ reserve T w i.castSucc lo hi+
      7*positive T w i lo hi+(receiptKeys T w i lo hi).card := by
  classical
  let tree:=splaySeq T w i.castSucc
  let xs:=rowHits T w i lo hi
  obtain ⟨mch,pre,post,inner,letters⟩:=scene_match tree (seq_bst bst _ _) (seq_member (has i) _ _) out bounds
  change contacts mch=xs at letters
  have uniq : (contacts mch).Nodup := letters ▸ hits_nodup (seq_bst bst _ _) out bounds
  have total:=pair_count mch
  have releases:=releases_pairs mch
  rw [pre,post,eyes_sided,eyes_sided,letters] at releases
  have heat:=bad_step w bst has bounds i out
  let S:=(singleKeys mch).toFinset
  have nS : S.card=(singleKeys mch).length := List.toFinset_card_of_nodup ((single_sublist mch).nodup uniq)
  let G:=S.filter fun y=>markedAt T w i.castSucc lo hi y
  have sh : ∀y∈S,y∈xs := by
    intro y mem
    rw [←letters]; exact (single_sublist mch).subset (List.mem_toFinset.mp mem)
  have gm : ∀y∈G,y∈S := fun _ hy=>(Finset.mem_filter.mp hy).1
  have good := marked_singles_cost w bst has exhaustive av distinct i out G (fun _ h=>sh _ (gm _ h))
    (fun _ h=>future _ (sh _ (gm _ h))) (fun _ h=>(Finset.mem_filter.mp h).2)
    (fun _ h=>inner ▸ (mem_singleKeys.mp (List.mem_toFinset.mp (gm _ h)))) (receiptKeys T w i lo hi) (by
      intro y hy hist
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (sh _ (gm _ hy)),hist⟩)
  have badsubset : S.filter (fun y=>¬markedAt T w i.castSucc lo hi y)⊆badSet T w i.castSucc lo hi∩xs.toFinset := by
    intro y failed
    have ⟨s,no⟩:=Finset.mem_filter.mp failed
    have p:=sh _ s
    exact Finset.mem_inter.mpr ⟨mem_bad.mpr ⟨visit_surface _ (seq_bst bst _ _) out bounds p,no⟩,List.mem_toFinset.mpr p⟩
  have nB:=Finset.card_le_card badsubset
  have partition:=Finset.card_filter_add_card_filter_not (s:=S) (p:=fun y=>markedAt T w i.castSucc lo hi y)
  change G.card+_=S.card at partition
  change xs.length+_≤_
  unfold reserve
  rw [splaySeq_succ]
  change xs.length+(2*eyes (clip lo hi (splay tree (w i)))+_) ≤ 2*eyes (clip lo hi tree)+_+_+_
  change (badSet T w i.castSucc lo hi ∩ xs.toFinset).card+_ ≤ _+2*positive T w i lo hi at heat
  rw [letters] at total
  by_cases empty:xs=[]
  · have pos:positive T w i lo hi=0 := by exact ite_eq_left empty
    have no:(singleKeys mch).length=0 := by rw [empty, List.length_nil] at total;omega
    simp only [pos,empty,↓reduceIte,List.length_nil] at heat releases ⊢
    omega
  · have pos:positive T w i lo hi=1 := by exact ite_eq_right empty
    simp only [pos,empty,↓reduceIte] at heat releases ⊢
    omega

#print axioms single_row
end SplayTraversal.Fringe
