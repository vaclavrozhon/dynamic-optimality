import Splay.PathCost

/-! The finite dictionary can be replaced by positive consecutive ranks.
Every successful search visits the same number of vertices after relabeling,
and its bottom-up rotations produce exactly the relabeled original tree. -/
namespace SplaySearch
open SplayTree BinaryTree
namespace Rank
variable {α β : Type}

private def frame (f : α→β) (u : Frame α) : Frame β := ⟨u.dir,f u.key,u.sibling.map f⟩

private theorem attach (f : α→β) (u : Frame α) (t : BinaryTree α) :
    (u.attach t).map f=(frame f u).attach (t.map f) := by
  rcases u with ⟨_ | _,k,s⟩ <;> rfl

private theorem bring (f : α→β) (d : Dir) (t : BinaryTree α) :
    (d.bringUp t).map f=d.bringUp (t.map f) := by
  cases d
  · rcases t with _ | ⟨k, _ | ⟨j,a,b⟩,r⟩ <;> rfl
  · rcases t with _ | ⟨k,l, _ | ⟨j,a,b⟩⟩ <;> rfl

private theorem child (f : α→β) (d e : Dir) (t : BinaryTree α) :
    (applyChild d e.bringUp t).map f=applyChild d e.bringUp (t.map f) := by
  cases t with
  | nil=>rfl
  | node k l r=>cases d <;> simp [applyChild,BinaryTree.map,bring]

private theorem up (f : α→β) (t : BinaryTree α) (fs : List (Frame α)) :
    (splayUp t fs).map f=splayUp (t.map f) (fs.map (frame f)) := by
  induction fs using List.twoStepInduction generalizing t with
  | nil=>rfl
  | singleton u=>
    change (u.dir.bringUp (u.attach t)).map f = (frame f u).dir.bringUp _
    rw [bring,attach];rfl
  | cons_cons a b fs ih=>
    simp only [splayUp,List.map_cons,ih,frame]
    split <;> simp only [child,attach,bring,frame]

variable [LinearOrder α] [LinearOrder β]

private theorem go (f : α→β) (x : α) (t : BinaryTree α)
    (eq : ∀y∈t,f x=f y ↔ x=y) (lt : ∀y∈t,f x<f y ↔ x<y) (fs : List (Frame α)) :
    descend.go (f x) (t.map f) (fs.map (frame f))=
      ((descend.go x t fs).1.map f,(descend.go x t fs).2.map (frame f)) := by
  induction t generalizing fs with
  | nil=>rfl
  | node k l r il ir=>
    have equal:=eq k .here; have less:=lt k .here
    by_cases same:x=k
    · subst k; simp [BinaryTree.map,descend.go]
    · by_cases low:x<k
      · simp only [BinaryTree.map,descend.go,equal,less,same,low,↓reduceIte]
        exact il (fun y m=>eq y (.left m)) (fun y m=>lt y (.left m)) (⟨.L,k,r⟩::fs)
      · simp only [BinaryTree.map,descend.go,equal,less,same,low,↓reduceIte]
        exact ir (fun y m=>eq y (.right m)) (fun y m=>lt y (.right m)) (⟨.R,k,l⟩::fs)

theorem preserves_search (f : α→β) (x : α) (t : BinaryTree α)
    (eq : ∀y∈t,f x=f y ↔ x=y) (lt : ∀y∈t,f x<f y ↔ x<y) :
    (descend (t.map f) (f x)).2.length=(descend t x).2.length ∧
    splay (t.map f) (f x)=(splay t x).map f := by
  have shape : descend (t.map f) (f x)=((descend t x).1.map f,(descend t x).2.map (frame f)) :=
    go f x t eq lt []
  refine ⟨by simp [shape],?_⟩
  simp only [splay,shape]
  cases a : descend t x with
  | mk focus fs=>
    cases focus with
    | nil=>cases fs <;> simp [BinaryTree.map,up,attach]
    | node k l r=>simpa only [BinaryTree.map] using (up f (.node k l r) fs).symm

omit [LinearOrder α] [LinearOrder β] in
def word (f : α→β) (w : List (End×α)) := w.map fun e=>(e.1,f e.2)

omit [LinearOrder α] [LinearOrder β] in
theorem peel {xs : List α} {w : List (End×α)} (p : Peel xs w) (f : α→β) :
    Peel (xs.map f) (word f w) := by
  induction p with
  | done=>exact .done _
  | left _ ih=>exact .left ih
  | @right x rest w _ ih=>simpa [word] using Peel.right (x:=f x) ih

omit [LinearOrder α] in
theorem queries_mem {xs : List α} {w : List (End×α)} (p : Peel xs w) :
    ∀e∈w,e.2∈xs := by
  induction p with
  | done=>simp
  | left _ ih=>
    intro e m; rcases List.mem_cons.mp m with rfl|m
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih _ m)
  | right _ ih=>
    intro e m; rcases List.mem_cons.mp m with rfl|m
    · simp
    · exact List.mem_append_left _ (ih _ m)

omit [LinearOrder α] [LinearOrder β] in
theorem map_keys (f : α→β) (t : BinaryTree α) : (t.map f).toKeyList=t.toKeyList.map f := by
  induction t <;> simp_all [BinaryTree.map,BinaryTree.toKeyList]

theorem all_visits (f : α→β) (S : List α) (T : BinaryTree α) (w : List (End×α))
    (mon : ∀x∈S,∀y∈S,x<y→f x<f y) (tree : ∀y∈T,y∈S) (keys : ∀e∈w,e.2∈S) :
    visits (T.map f) (word f w)=visits T w := by
  induction w generalizing T with
  | nil=>rfl
  | cons e w ih=>
    let x:=e.2
    have vx:=keys e List.mem_cons_self
    have lt (y) (hy : y∈T) : f x<f y↔x<y := by
      constructor
      · intro h;rcases lt_trichotomy x y with low|eq|high
        · exact low
        · exact (lt_irrefl _ (eq ▸ h)).elim
        · exact (lt_asymm h (mon y (tree _ hy) x vx high)).elim
      · exact mon _ vx _ (tree _ hy)
    have eq (y) (hy : y∈T) : f x=f y ↔ x=y := by
      constructor
      · intro h;rcases lt_trichotomy x y with low|same|high
        · exact (ne_of_lt (lt y hy |>.mpr low) h).elim
        · exact same
        · exact (ne_of_gt (mon _ (tree _ hy) _ vx high) h).elim
      · exact congrArg f
    obtain ⟨fee,same⟩:=preserves_search f x T eq lt
    rcases e with ⟨side,key⟩
    change (descend (T.map f) (f x)).2.length+1+visits (splay (T.map f) (f x)) (word f w)=
      (descend T x).2.length+1+visits (splay T x) w
    rw [fee,same]
    congr 1
    apply ih
    · intro y hy;apply tree
      exact mem_iff_mem_toKeyList.mpr ((toKeyList_splay T x) ▸ mem_iff_mem_toKeyList.mp hy)
    · intro a ha; exact keys _ (List.mem_cons_of_mem _ ha)

def rank (xs : List α) (x : α) := xs.idxOf x+1

private theorem rank_strict (xs : List α) (sorted : xs.Pairwise (·<·)) :
    ∀ x∈xs, ∀ y∈xs, x < y → rank xs x < rank xs y := by
  intro x hx y hy diff
  have vx:=List.idxOf_lt_length_iff.mpr hx
  have vy:=List.idxOf_lt_length_iff.mpr hy
  have atX:=List.getElem_idxOf vx
  have atY:=List.getElem_idxOf vy
  have less : xs.idxOf x<xs.idxOf y := by
    rcases Nat.lt_trichotomy (xs.idxOf x) (xs.idxOf y) with a|b|c
    · exact a
    · have same:xs[xs.idxOf x]=xs[xs.idxOf y] := by simp only [b]
      exact (ne_of_lt diff (atX.symm.trans (same.trans atY))).elim
    · have flip:=sorted.rel_getElem_of_lt vy vx c
      rw [atX,atY] at flip;exact (lt_asymm diff flip).elim
  simpa [rank] using less

theorem consecutive (xs : List α) (nd : xs.Nodup) :
    xs.map (rank xs)=List.range' 1 xs.length := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have valid : i<xs.length := by simpa using hi
    simp [rank,nd.idxOf_getElem i valid,Nat.add_comm]

end Rank

variable {α : Type} [LinearOrder α]

theorem normalize_path (T : BinaryTree α) (bst : T.IsBST) {w : List (End×α)}
    (p : Peel T.toKeyList w) :
    ∃U : BinaryTree Nat,∃v : List (End×Nat), U.IsBST ∧
      U.toKeyList=List.range' 1 T.toKeyList.length ∧ Peel U.toKeyList v ∧
      v.length=w.length ∧ visits U v=visits T w := by
  let names:=T.toKeyList
  let f:=Rank.rank names
  have sorted := (IsBST_iff_toKeyList_sorted T).mp bst
  have strict:=Rank.rank_strict names sorted
  have keys:=(Rank.map_keys f T).trans (Rank.consecutive names sorted.nodup)
  refine ⟨T.map f,Rank.word f w,?_,keys,?_,by simp [Rank.word],?_⟩
  · rw [IsBST_iff_toKeyList_sorted,Rank.map_keys,List.pairwise_map]
    exact sorted.imp_of_mem (fun hx hy lt=>strict _ hx _ hy lt)
  · rw [Rank.map_keys];exact Rank.peel p f
  · exact Rank.all_visits f names T w strict (fun y h=>mem_iff_mem_toKeyList.mp h) (Rank.queries_mem p)

end SplaySearch
