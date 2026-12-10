import SplayTraversal.DateNative
import SplayTraversal.StrictDateCounting

/-! A same-date run on a literal search goes from its first edge into one
spine, optionally into a losing tooth, then out at most once. -/
namespace SplayTraversal.Physical.Date
open SplayTree BinaryTree SplayOrdinary Counting

/-- A prefix of the actual decision edges of a physical downward path. -/
inductive Walk (h : Height) : BinaryTree Nat → List Cell → Prop
  | stop (T : BinaryTree Nat) : Walk h T []
  | left {k l r xs} (tail : Walk h l xs) : Walk h (.node k l r) ((h k,false)::xs)
  | right {k l r xs} (tail : Walk h r xs) : Walk h (.node k l r) ((h k,true)::xs)

inductive UniformWalk (h : Height) (v : Int) : BinaryTree Nat → List Bool → Prop
  | stop (T : BinaryTree Nat) : UniformWalk h v T []
  | left {k l r xs} (tied : h k=v) (tail : UniformWalk h v l xs) :
      UniformWalk h v (.node k l r) (false::xs)
  | right {k l r xs} (tied : h k=v) (tail : UniformWalk h v r xs) :
      UniformWalk h v (.node k l r) (true::xs)

def cells (h : Height) (T : BinaryTree Nat) (x : Nat) : List Cell :=
  ((descend T x).2.reverse).map (fun f=>(h f.key,decide (f.dir=.R)))

theorem native_walk (h : Height) (T : BinaryTree Nat) (x : Nat) : Walk h T (cells h T x) := by
  induction T with
  | nil => exact .stop _
  | node k l r il ir =>
    rcases lt_trichotomy x k with low|eq|high
    · simpa [cells,descend_node_lt low] using (Walk.left (k:=k) (r:=r) il)
    · subst k;simpa [cells,descend_node_eq] using (Walk.stop (h:=h) (.node x l r))
    · simpa [cells,descend_node_gt high] using (Walk.right (k:=k) (l:=l) ir)

theorem walk_mem {h T xs} (w : Walk h T xs) {c} (inWord : c∈xs) : ∃y∈T,h y=c.1 := by
  induction w with
  | stop _ => simp at inWord
  | @left k l r xs _ ih =>
    rcases List.mem_cons.1 inWord with rfl|tail
    · exact ⟨_,Mem.here,rfl⟩
    · obtain ⟨y,m,date⟩:=ih tail;exact ⟨y,.left m,date⟩
  | @right k l r xs _ ih =>
    rcases List.mem_cons.1 inWord with rfl|tail
    · exact ⟨_,Mem.here,rfl⟩
    · obtain ⟨y,m,date⟩:=ih tail;exact ⟨y,.right m,date⟩

theorem walk_dates {h T xs} (w : Walk h T xs) (heap : Heap h T) :
    xs.Pairwise (fun a b=>b.1≤a.1) := by
  induction w with
  | stop _ => exact .nil
  | left tail ih =>
    apply List.pairwise_cons.2
    refine ⟨?_,ih heap.2.2.1⟩
    intro c m;obtain ⟨y,ym,eq⟩:=walk_mem tail m;exact eq ▸ heap.1 y ym
  | right tail ih =>
    apply List.pairwise_cons.2
    refine ⟨?_,ih heap.2.2.2⟩
    intro c m;obtain ⟨y,ym,eq⟩:=walk_mem tail m;exact eq ▸ heap.2.1 y ym

theorem start_after {h T pre tail} (w : Walk h T (pre++tail)) :
    ∃S,WholeSubtree S T ∧ Walk h S tail := by
  induction pre generalizing T with
  | nil => exact ⟨T,.root,w⟩
  | cons c pre ih =>
    cases w with
    | left w => obtain ⟨S,sub,on⟩:=ih w;exact ⟨S,.left sub,on⟩
    | right w => obtain ⟨S,sub,on⟩:=ih w;exact ⟨S,.right sub,on⟩

theorem uniform_prefix {h T v mid tail} (w : Walk h T (mid++tail))
    (same : ∀c∈mid,c.1=v) : UniformWalk h v T (mid.map Prod.snd) := by
  induction mid generalizing T with
  | nil => exact .stop _
  | cons c mid ih =>
    cases w with
    | left w => exact .left (same _ (.head _)) (ih w (fun a m=>same a (.tail _ m)))
    | right w => exact .right (same _ (.head _)) (ih w (fun a m=>same a (.tail _ m)))

theorem cold_empty {h v T xs} (c : Cold h v T) (w : UniformWalk h v T xs) : xs=[] := by
  cases w with
  | stop => rfl
  | left tied _ => exact ((c _ Mem.here).ne tied).elim
  | right tied _ => exact ((c _ Mem.here).ne tied).elim

private theorem tooth_short {h v T xs} (tooth : Tooth h v T) (w : UniformWalk h v T xs) :
    xs.length≤1 := by
  cases tooth with
  | cold c => simp [cold_empty c w]
  | tied _ lc rc =>
    cases w with
    | stop => decide
    | left _ w => simp [cold_empty lc w]
    | right _ w => simp [cold_empty rc w]

private theorem spine_word {h v d T xs} (sp : Spine h v d T) (w : UniformWalk h v T xs) :
    ∃k side, side.length≤2 ∧ xs=List.replicate k (decide (d=.R))++side := by
  induction sp generalizing xs with
  | cold c => exact ⟨0,[],by decide,cold_empty c w⟩
  | grow top follow side ih =>
    cases d with
    | L =>
      cases w with
      | stop => exact ⟨0,[],by decide,rfl⟩
      | left _ w =>
        obtain ⟨k,s,small,eq⟩:=ih w
        exact ⟨k+1,s,small,by simp [eq,List.replicate_succ]⟩
      | right _ w => exact ⟨0,_,by simpa using Nat.succ_le_succ (tooth_short side w),rfl⟩
    | R =>
      cases w with
      | stop => exact ⟨0,[],by decide,rfl⟩
      | right _ w =>
        obtain ⟨k,s,small,eq⟩:=ih w
        exact ⟨k+1,s,small,by simp [eq,List.replicate_succ]⟩
      | left _ w => exact ⟨0,_,by simpa using Nat.succ_le_succ (tooth_short side w),rfl⟩

private theorem prefix_armored (a d : Bool) (k : Nat) (s : List Bool) (small : s.length≤2) :
    Armored (a::(List.replicate k d++s)) := by
  cases s with
  | nil => exact ⟨a,d,false,false,k,[],[false,false],by simp⟩
  | cons b s => cases s with
    | nil => exact ⟨a,d,b,false,k,[],[false],by simp⟩
    | cons c s =>
      have empty : s=[] := by simpa using small
      subst s
      exact ⟨a,d,b,c,k,[],[],by simp⟩

theorem uniform_armored {h T v xs} (valid : Valid h T) (walk : UniformWalk h v T xs) :
    Armored xs := by
  cases walk with
  | stop => exact armor_nil
  | left eq w =>
    obtain ⟨⟨d,sp⟩,_,_,_⟩:=valid
    rw [eq] at sp
    obtain ⟨k,s,small,rfl⟩:=spine_word sp w
    exact prefix_armored false _ _ _ small
  | right eq w =>
    obtain ⟨_,⟨d,sp⟩,_,_⟩:=valid
    rw [eq] at sp
    obtain ⟨k,s,small,rfl⟩:=spine_word sp w
    exact prefix_armored true _ _ _ small

theorem walk_plateaus {h T xs} (valid : Valid h T) (walk : Walk h T xs) : EveryPlateau xs := by
  intro pre mid post d eq same
  rw [eq] at walk
  obtain ⟨s,sub,w⟩:=start_after (pre:=pre) (tail:=mid++post) (List.append_assoc .. ▸ walk)
  exact uniform_armored (valid_whole valid sub) (uniform_prefix w same)

theorem native_plateaus {h T} (ok : Valid h T) (x : Nat) : EveryPlateau (cells h T x) :=
  walk_plateaus ok (native_walk h T x)

#print axioms native_plateaus
end SplayTraversal.Physical.Date
