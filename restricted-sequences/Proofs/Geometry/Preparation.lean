import Heights.Replay

/-! A one-sided empty-start compiler of weak Cartesian profiles. The
unlabelled target alphabet is the ordered tree of its equal-maximum
levels. Real keys are introduced by left pushes, auxiliary keys by right
pushes, and every right pop removes one of the auxiliary keys. -/
namespace DequePreparation
open DequeHeights DequeReduction Ghosts DequeNormalization

mutual
  inductive RealTree where
    | gap
    | node (first : RealTree) (more : RealChildren) (last : RealTree)
    deriving Repr
  inductive RealChildren where
    | nil
    | cons (head : RealTree) (tail : RealChildren)
    deriving Repr
end

def RealChildren.length : RealChildren → Nat
  | .nil => 0
  | .cons _ tail => tail.length + 1

mutual
  def RealTree.keys : RealTree → Nat
    | .gap => 0
    | .node f ms z => 1 + ms.length + f.keys + ms.keys + z.keys
  def RealChildren.keys : RealChildren → Nat
    | .nil => 0
    | .cons x xs => x.keys + xs.keys
end

mutual
  def RealTree.ties : RealTree → Nat
    | .gap => 0
    | .node f ms z => ms.length + f.ties + ms.ties + z.ties
  def RealChildren.ties : RealChildren → Nat
    | .nil => 0
    | .cons x xs => x.ties + xs.ties
end

def RealTree.off : RealTree → Nat
  | .gap => 0
  | .node f ms z => f.keys + ms.keys + z.off

mutual
  theorem RealTree.ties_le : ∀ r : RealTree, r.ties ≤ r.keys
    | .gap => Nat.le_refl _
    | .node f ms z => by
      have a:=f.ties_le; have b:=ms.ties_le; have c:=z.ties_le
      simp only [RealTree.keys, RealTree.ties]; omega
  theorem RealChildren.ties_le : ∀ cs : RealChildren, cs.ties ≤ cs.keys
    | .nil => Nat.le_refl _
    | .cons x xs => by
      have a:=x.ties_le; have b:=xs.ties_le
      simp only [RealChildren.keys, RealChildren.ties]; omega
end

theorem RealTree.off_le : ∀ r : RealTree, r.off ≤ r.keys
  | .gap => Nat.le_refl _
  | .node f ms z => by
    have hr := z.off_le
    simp only [RealTree.keys, RealTree.off]; omega

abbrev Shape := View Unit

def plate (first : Shape) (more : List Shape) (last : Shape) : Shape :=
  match more with
  | [] => .branch first last []
  | second :: tail => .branch first second (tail ++ [last])

theorem pack_plate (first last : Shape) (more : List Shape) :
    pack (first :: (more ++ [last])) = some (plate first more last) := by
  cases more <;> rfl

mutual
  def RealTree.view : RealTree → Shape
    | .gap => .gap ()
    | .node f ms z => plate f.view ms.views z.view
  def RealChildren.views : RealChildren → List Shape
    | .nil => []
    | .cons x xs => x.view :: xs.views
end

@[simp] theorem RealChildren.length_views : ∀ ms : RealChildren, ms.views.length = ms.length
  | .nil => rfl
  | .cons _ xs => by simp [RealChildren.views, RealChildren.length, xs.length_views]

/-- The last child of a real plateau may already contain right dummies.
Every other child is a pure real tree. A dummy root is a strict binary
node with its whole previous subtree on the left and an empty right side. -/
inductive Stage where
  | gap
  | dummy (left : Stage)
  | real (first : RealTree) (more : RealChildren) (last : Stage)
  deriving Repr

def Stage.ofReal : RealTree → Stage
  | .gap => .gap
  | .node f ms z => .real f ms (.ofReal z)

def Stage.view : Stage → Shape
  | .gap => .gap ()
  | .dummy s => .branch s.view (.gap ()) []
  | .real f ms s => plate f.view ms.views s.view

def Stage.reals : Stage → Nat
  | .gap => 0
  | .dummy s => s.reals
  | .real f ms s => 1 + ms.length + f.keys + ms.keys + s.reals

def Stage.dummies : Stage → Nat
  | .gap => 0
  | .dummy s => s.dummies + 1
  | .real _ _ s => s.dummies

def Stage.off : Stage → Nat
  | .gap => 0
  | .dummy s => s.off
  | .real f ms s => f.keys + ms.keys + s.off

def Stage.ties : Stage → Nat
  | .gap => 0
  | .dummy s => s.ties
  | .real f ms s => ms.length + f.ties + ms.ties + s.ties

def Stage.budget (s : Stage) : Nat := s.reals + 4*s.off + 2*s.ties + s.dummies
def Stage.touchBudget (s : Stage) : Nat := s.reals + 7*s.off + 4*s.ties + s.dummies

/-- Expand one equal-maximum level into a right chain of strict nodes. -/
def chain : RealChildren → Stage → Stage
  | .nil, s => s
  | .cons x xs, s => .real x .nil (chain xs s)

theorem chain_numbers (ms : RealChildren) (s : Stage) :
    (chain ms s).reals = ms.length + ms.keys + s.reals ∧
    (chain ms s).dummies = s.dummies ∧
    (chain ms s).off = ms.keys + s.off ∧
    (chain ms s).ties = ms.ties + s.ties := by
  cases ms with
  | nil => simp [chain,RealChildren.length,RealChildren.keys,RealChildren.ties]
  | cons x xs =>
    rcases chain_numbers xs s with ⟨a,b,c,d⟩
    simp only [chain,Stage.reals,Stage.dummies,Stage.off,Stage.ties,RealChildren.length,
      RealChildren.keys,RealChildren.ties,a,b,c,d]; simp [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

def numberOf (r : RealTree) := r.keys

theorem real_numbers : ∀ r : RealTree,
    (Stage.ofReal r).reals=r.keys ∧ (Stage.ofReal r).dummies=0 ∧
    (Stage.ofReal r).off=r.off ∧ (Stage.ofReal r).ties=r.ties ∧ (Stage.ofReal r).view=r.view
  | .gap => ⟨rfl,rfl,rfl,rfl,rfl⟩
  | .node f ms z => by
    have ⟨a,b,c,d,e⟩ := real_numbers z
    simp only [Stage.ofReal,Stage.reals,Stage.dummies,Stage.off,Stage.ties,Stage.view,
      RealTree.keys,RealTree.off,RealTree.ties,RealTree.view,a,b,c,d,e]; simp

end DequePreparation

namespace DequePreparation
open DequeHeights DequeReduction Ghosts DequeNormalization

structure RightPop (v w : Shape) (n : Nat) : Prop where
  witness : ∃ path, Parts .right v () path ∧ pack path.reverse = some w ∧ path.length = n

theorem add_right {child top trimmed : Shape} {previous : List Shape} {path : List Shape}
    (hp : Parts .right child () path) (hne : previous ≠ [])
    (buildTop : pack (previous ++ [child]) = some top)
    (buildTrim : pack previous = some trimmed) :
    Parts .right top () (path ++ [trimmed]) := by
  cases h : previous.reverse with
  | nil => simp_all
  | cons x xs =>
    refine Parts.branch x xs hp ?_ ?_
    · change pack ((child :: x :: xs).reverse) = some top
      rw [← h]; simpa using buildTop
    · change pack ((x :: xs).reverse) = some trimmed
      rw [← h]; simpa using buildTrim

theorem add_single (x child : Shape) {path : List Shape}
    (hp : Parts .right child () path) :
    Parts .right (.branch x child []) () (path ++ [x]) :=
  add_right (previous := [x]) hp (by simp) rfl rfl

theorem dummy_parts (s : Stage) : Parts .right (Stage.dummy s).view () [s.view] :=
  add_single _ _ (Parts.gap (s:=.right) ())

theorem chain_parts (ms : RealChildren) (s : Stage) {path : List Shape}
    (hp : Parts .right s.view () path) :
    Parts .right (chain ms s).view () (path ++ ms.views.reverse) := by
  cases ms with
  | nil => simpa [chain,RealChildren.views] using hp
  | cons x xs =>
    have p := add_single x.view _ (chain_parts xs s hp)
    simpa [chain,Stage.view,RealChildren.views,plate,List.append_assoc] using p

theorem restore_plate (f : RealTree) (ms : RealChildren) (s : Stage) :
    RightPop (chain (.cons f ms) (.dummy s)).view (Stage.real f ms s).view (ms.length+2) := by
  have parts := chain_parts (.cons f ms) (.dummy s) (dummy_parts s)
  refine ⟨_,parts,?_,?_⟩
  · simpa [RealChildren.views,Stage.view] using pack_plate f.view s.view ms.views
  · simp [RealChildren.views]

def inter (f : RealTree) (ms : RealChildren) (b : RealTree) (s : Stage) : Shape :=
  plate f.view (ms.views ++ [b.view]) (Stage.dummy s).view

theorem promote_first (f : RealTree) (ms : RealChildren) (b : RealTree) (s : Stage) :
    RightPop (chain (.cons f ms) (.real b .nil (.dummy (.dummy s)))).view
      (inter f ms b s) (ms.length+3) := by
  have source := dummy_parts (.dummy s)
  have above : Parts .right (Stage.real b .nil (.dummy (.dummy s))).view ()
      ([(Stage.dummy s).view] ++ [b.view]) := add_single b.view _ source
  have parts := chain_parts (.cons f ms) (.real b .nil (.dummy (.dummy s))) above
  refine ⟨_,parts,?_,?_⟩
  · simpa [RealChildren.views,inter,List.append_assoc] using
      pack_plate f.view (Stage.dummy s).view (ms.views ++ [b.view])
  · simp [RealChildren.views]

theorem promote_second (f : RealTree) (ms : RealChildren) (b : RealTree) (s : Stage) :
    RightPop (inter f ms b s) (Stage.real (.node f ms b) .nil s).view 2 := by
  have bp : pack ((f.view :: (ms.views ++ [b.view])) ++ [(Stage.dummy s).view]) =
      some (inter f ms b s) := by
    simpa [inter,List.append_assoc] using
      pack_plate f.view (Stage.dummy s).view (ms.views ++ [b.view])
  have p := add_right (previous := f.view :: (ms.views ++ [b.view])) (dummy_parts s)
      (by simp) bp (pack_plate f.view b.view ms.views)
  exact ⟨_,p,rfl,rfl⟩

/-- The two integer counters describe the surviving left and right births.
In particular each certified right pop removes a live right birth. -/
inductive OneRun : Shape → Nat → Nat → Nat → Nat → Prop where
  | start : OneRun (.gap ()) 0 0 0 0
  | left {v l r t c} (prior : OneRun v l r t c) :
      OneRun (.branch (.gap ()) v []) (l+1) r (t+1) (c+1)
  | right {v l r t c} (prior : OneRun v l r t c) :
      OneRun (.branch v (.gap ()) []) l (r+1) (t+1) (c+1)
  | pop {v w l r t c m} (prior : OneRun v l (r+1) t c) (step : RightPop v w m) :
      OneRun w l r (t+1) (c+m)

end DequePreparation

namespace DequePreparation
open DequeHeights DequeReduction Ghosts DequeNormalization

abbrev Prepared (s : Stage) : Prop :=
  ∃ t c, OneRun s.view s.reals s.dummies t c ∧ t ≤ s.budget ∧ c ≤ s.touchBudget

private theorem tied_numbers (f g : RealTree) (gs : RealChildren) (s : Stage) :
    let old := Stage.real f (.cons g gs) s
    let pre := chain (.cons f (.cons g gs)) (.dummy s)
    pre.reals = old.reals ∧ pre.dummies = old.dummies + 1 ∧
    pre.budget + 1 ≤ old.budget ∧ pre.touchBudget + ((RealChildren.cons g gs).length+2) ≤ old.touchBudget := by
  dsimp only
  obtain ⟨a,b,c,d⟩ := chain_numbers (.cons f (.cons g gs)) (.dummy s)
  simp only [Stage.budget,Stage.touchBudget,a,b,c,d,Stage.reals,Stage.dummies,
    Stage.off,Stage.ties,RealChildren.keys,RealChildren.ties,RealChildren.length]
  refine ⟨?_,trivial,?_,?_⟩ <;> omega

private theorem promotion_numbers (f b : RealTree) (ms : RealChildren) (s : Stage) :
    let old := Stage.real (.node f ms b) .nil s
    let pre := chain (.cons f ms) (.real b .nil (.dummy (.dummy s)))
    pre.reals = old.reals ∧ pre.dummies = old.dummies + 2 ∧
    pre.budget + 2 ≤ old.budget ∧ pre.touchBudget + (ms.length+3) + 2 ≤ old.touchBudget := by
  dsimp only
  obtain ⟨a,b,c,d⟩ := chain_numbers (.cons f ms) (.real b .nil (.dummy (.dummy s)))
  simp only [Stage.budget,Stage.touchBudget,a,b,c,d,Stage.reals,Stage.dummies,
    Stage.off,Stage.ties,RealChildren.keys,RealChildren.ties,RealChildren.length,
    RealTree.keys,RealTree.ties]
  refine ⟨?_,trivial,?_,?_⟩ <;> omega

theorem prepare_step (v : Stage) (smaller : ∀ w, w.budget < v.budget → Prepared w) : Prepared v := by
  cases v with
  | gap => exact ⟨0,0,.start,Nat.le_refl _,Nat.le_refl _⟩
  | dummy s =>
    have be : (Stage.dummy s).budget = s.budget+1 := by
      simp [Stage.budget,Stage.reals,Stage.off,Stage.ties,Stage.dummies,Nat.add_assoc]
    have ce : (Stage.dummy s).touchBudget = s.touchBudget+1 := by
      simp [Stage.touchBudget,Stage.reals,Stage.off,Stage.ties,Stage.dummies,Nat.add_assoc]
    obtain ⟨t,c,run,tl,cl⟩ := smaller s (by omega)
    exact ⟨t+1,c+1,.right run,by omega,by omega⟩
  | real f ms s =>
    cases ms with
    | nil =>
      cases f with
      | gap =>
        let old := Stage.real .gap .nil s
        have be : old.budget = s.budget+1 := by
          simp [old,Stage.budget,Stage.reals,Stage.off,Stage.ties,Stage.dummies,
            RealChildren.keys,RealChildren.ties,RealChildren.length,RealTree.keys,RealTree.ties]; omega
        have ce : old.touchBudget = s.touchBudget+1 := by
          simp [old,Stage.touchBudget,Stage.reals,Stage.off,Stage.ties,Stage.dummies,
            RealChildren.keys,RealChildren.ties,RealChildren.length,RealTree.keys,RealTree.ties]; omega
        obtain ⟨t,c,run,tl,cl⟩ := smaller s (by change s.budget < old.budget; omega)
        refine ⟨t+1,c+1,?_,?_,?_⟩
        · simpa [Stage.view,Stage.reals,Stage.dummies,RealChildren.length,RealChildren.keys,RealTree.keys,
            RealTree.view,RealChildren.views,plate,Nat.add_comm] using OneRun.left run
        · change _ ≤ old.budget; omega
        · change _ ≤ old.touchBudget; omega
      | node f ms b =>
        let old := Stage.real (.node f ms b) .nil s
        let pre := chain (.cons f ms) (.real b .nil (.dummy (.dummy s)))
        have ⟨nr,nd,de,dc⟩ := promotion_numbers f b ms s
        change pre.reals=old.reals at nr
        change pre.dummies=old.dummies+2 at nd
        change pre.budget+2≤old.budget at de
        change pre.touchBudget+(ms.length+3)+2≤old.touchBudget at dc
        obtain ⟨t,c,run,tl,cl⟩ := smaller pre (by change pre.budget < old.budget; omega)
        rw [nr,nd] at run
        have first := OneRun.pop run (promote_first f ms b s)
        have second := OneRun.pop first (promote_second f ms b s)
        refine ⟨_,_,second,?_,?_⟩
        · change _ ≤ old.budget; omega
        · change _ ≤ old.touchBudget; omega
    | cons g gs =>
      let old := Stage.real f (.cons g gs) s
      let pre := chain (.cons f (.cons g gs)) (.dummy s)
      have ⟨nr,nd,de,dc⟩ := tied_numbers f g gs s
      change pre.reals=old.reals at nr
      change pre.dummies=old.dummies+1 at nd
      change pre.budget+1≤old.budget at de
      change pre.touchBudget+((RealChildren.cons g gs).length+2)≤old.touchBudget at dc
      obtain ⟨t,c,run,tl,cl⟩ := smaller pre (by change pre.budget < old.budget; omega)
      rw [nr,nd] at run
      have last := OneRun.pop run (restore_plate f (.cons g gs) s)
      refine ⟨_,_,last,?_,?_⟩
      · change _ ≤ old.budget; omega
      · change _ ≤ old.touchBudget; omega

theorem compile_stage (s : Stage) : Prepared s := by
  generalize h : s.budget = n
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih => exact prepare_step s (fun w lt => ih w.budget (h ▸ lt) w rfl)

theorem prepare_tree (r : RealTree) :
    ∃ t c, OneRun r.view r.keys 0 t c ∧ t ≤ 7*r.keys ∧ c ≤ 12*r.keys := by
  obtain ⟨t,c,run,tc,cc⟩ := compile_stage (Stage.ofReal r)
  obtain ⟨a,b,x,y,v⟩ := real_numbers r
  have off := r.off_le
  have ties := r.ties_le
  rw [a,b,v] at run
  simp [Stage.budget,Stage.touchBudget,a,b,x,y] at tc cc
  exact ⟨t,c,run,by omega,by omega⟩

end DequePreparation
#print axioms DequePreparation.prepare_tree

namespace DequePreparation
open DequeHeights DequeReduction Ghosts DequeNormalization

def splitLast (a : RealTree) : RealChildren → RealChildren × RealTree
  | .nil => (.nil,a)
  | .cons y ys => let (inner,last) := splitLast y ys; (.cons a inner,last)

theorem split_numbers (a : RealTree) (xs : RealChildren) :
    (splitLast a xs).1.length = xs.length ∧
    (splitLast a xs).1.keys + (splitLast a xs).2.keys = a.keys + xs.keys ∧
    (splitLast a xs).1.views ++ [(splitLast a xs).2.view] = a.view :: xs.views := by
  cases xs with
  | nil => simp [splitLast,RealChildren.keys,RealChildren.views]
  | cons x xs =>
    obtain ⟨n,k,v⟩ := split_numbers x xs
    cases e : splitLast x xs with
    | mk inner last =>
      simp [e] at n k v
      simp [splitLast,e,RealChildren.length,RealChildren.keys,RealChildren.views,n,v,
        Nat.add_assoc,k]

mutual
  def unlabel : Tree → RealTree
    | .gap => .gap
    | .branch _ a b cs => let (middle,last) := splitLast (unlabel b) (unlabelChildren cs)
                          .node (unlabel a) middle last
  def unlabelChildren : Children → RealChildren
    | .nil => .nil
    | .cons x xs => .cons (unlabel x) (unlabelChildren xs)
end

mutual
  theorem unlabel_profile : ∀ t : Tree, (unlabel t).view = shape t ∧ (unlabel t).keys = (keys t).length
    | .gap => ⟨rfl,rfl⟩
    | .branch h a b cs => by
      obtain ⟨va,na⟩ := unlabel_profile a
      obtain ⟨vb,nb⟩ := unlabel_profile b
      obtain ⟨vc,nc⟩ := unlabel_children_profile h cs
      have ⟨len,count,ordered⟩ := split_numbers (unlabel b) (unlabelChildren cs)
      cases e : splitLast (unlabel b) (unlabelChildren cs) with
      | mk mid last =>
        simp only [e] at len count ordered
        refine ⟨?_,?_⟩
        · apply Option.some.inj
          simp only [unlabel,e,RealTree.view]
          rw [← pack_plate,ordered,va,vb,vc]
          rfl
        · simp only [unlabel,e,RealTree.keys,keys,List.length_append,List.length_cons]
          omega
  theorem unlabel_children_profile (h : Int) : ∀ cs : Children,
      (unlabelChildren cs).views=shapes cs ∧
      (unlabelChildren cs).length+(unlabelChildren cs).keys=(suffix h cs).length
    | .nil => ⟨rfl,rfl⟩
    | .cons x xs => by
      obtain ⟨v,n⟩ := unlabel_profile x
      obtain ⟨vv,nn⟩ := unlabel_children_profile h xs
      simp only [unlabelChildren,RealChildren.views,RealChildren.length,RealChildren.keys,
        shapes,suffix,List.length_cons,List.length_append,v,vv,n,true_and]
      omega
end

theorem prepare_profile (xs : List Int) :
    ∃ t c, OneRun (shape (build xs)) xs.length 0 t c ∧ t ≤ 7*xs.length ∧ c ≤ 12*xs.length := by
  have ⟨v,n⟩ := unlabel_profile (build xs)
  rw [keys_build] at n
  simpa only [v,n] using prepare_tree (unlabel (build xs))

theorem physical_right {u : Tree} {v w : Shape} {n : Nat} (hs : shape u=v) (row : RightPop v w n) (t : Int) :
    shape (treeStep t .popR u) = w ∧ treeCost .popR u = n ∧ keys u ≠ [] := by
  obtain ⟨path,cert,post,cost⟩ := row.witness
  have engine := parts_seen .right (turn .right u)
  have before : seen .right (turn .right u) = shape u := by simp [seen]
  rw [before,hs] at engine
  have same := (engine.functional cert).2
  refine ⟨?_,?_,?_⟩
  · change seen .right (join t (parts (turn .right u))) = w
    rw [seen_join, same]
    simp [joinShapes,orient,post]
  · change (parts (turn .right u)).length=n
    simpa [cost] using congrArg List.length same
  · cases u with
    | gap => simp [turn,mirror,parts] at same; subst path; simp [pack] at post
    | branch h a b cs =>
      simp [keys]

end DequePreparation
#print axioms DequePreparation.prepare_profile

namespace DequePreparation
open DequeHeights DequeReduction Ghosts DequeNormalization

/-- True-side stack discipline on the literal operation sequence. -/
inductive SideWord : List Operation → Nat → Nat → Prop where
  | empty : SideWord [] 0 0
  | left {w l r} (prior : SideWord w l r) : SideWord (w ++ [.pushL]) (l+1) r
  | right {w l r} (prior : SideWord w l r) : SideWord (w ++ [.pushR]) l (r+1)
  | pop {w l r} (prior : SideWord w l (r+1)) : SideWord (w ++ [.popR]) l r

def cap : List Int → Int
  | [] => 0
  | x::xs => max x (cap xs)

theorem le_cap {x : Int} {xs : List Int} (m : x∈xs) : x ≤ cap xs := by
  induction xs with
  | nil => simp at m
  | cons y ys ih =>
    rcases List.mem_cons.mp m with eq|mem
    · subst y; exact Int.le_max_left _ _
    · exact Int.le_trans (ih mem) (Int.le_max_right _ _)

theorem tree_snoc (p : Program) (t : Tree) (a : Int) (op : Operation) :
    treeRun t (p++[(a,op)]) = treeStep a op (treeRun t p) ∧
    treeRunCost t (p++[(a,op)]) = treeRunCost t p + treeCost op (treeRun t p) := by
  induction p generalizing t with
  | nil => simp [treeRun,treeRunCost]
  | cons row rest ih =>
    obtain ⟨date,k⟩ := row
    obtain ⟨x,y⟩ := ih (treeStep date k t)
    simp [treeRun,treeRunCost,x,y,Nat.add_assoc]

theorem fresh_snoc {p : Program} {xs : List Int} {a : Int} {op : Operation}
    (old : Fresh xs p) (admit : ∀h∈heightRun xs p,h<a) :
    Fresh xs (p++[(a,op)]) := by
  induction p generalizing xs with
  | nil => exact ⟨admit,trivial⟩
  | cons row rest ih => exact ⟨old.1,ih old.2 admit⟩

theorem legal_snoc {p : Program} {xs : List Int} {a : Int} {op : Operation}
    (old : Legal xs p) (admit : LegalOp op (heightRun xs p)) :
    Legal xs (p++[(a,op)]) := by
  induction p generalizing xs with
  | nil => exact ⟨admit,trivial⟩
  | cons row rest ih => exact ⟨old.1,ih old.2 admit⟩

structure Realization (v : Shape) (l r t c : Nat) where
  program : Program
  fresh : Fresh [] program
  legal : Legal [] program
  increasing : program.Pairwise fun a b => a.1<b.1
  sides : SideWord (program.map Prod.snd) l r
  length : program.length=t
  shapeOK : shape (treeRun .gap program)=v
  treeCostOK : treeRunCost .gap program=c

theorem extend_realization {v : Shape} {l r t c : Nat} (run : Realization v l r t c)
    (op : Operation) (w : Shape) (m l' r' : Nat)
    (admit : LegalOp op (keys (treeRun .gap run.program)))
    (shapeOK : ∀a,shape (treeStep a op (treeRun .gap run.program))=w)
    (costOK : treeCost op (treeRun .gap run.program)=m)
    (sides : SideWord (run.program.map Prod.snd ++ [op]) l' r') :
    Nonempty (Realization w l' r' (t+1) (c+m)) := by
  let old := treeRun .gap run.program
  let dates := run.program.map Prod.fst
  let a := cap (keys old ++ dates)+1
  have top : ∀x∈keys old,x<a := by
    intro x hx
    have hi : x ≤ cap (keys old ++ dates) := le_cap (List.mem_append_left _ hx)
    dsimp [a]; omega
  have recent : ∀q∈run.program,q.1<a := by
    intro q hq
    have m : q.1∈dates := List.mem_map_of_mem hq
    have hi : q.1 ≤ cap (keys old ++ dates) := le_cap (List.mem_append_right _ m)
    dsimp [a]; omega
  have allkeys : keys old = heightRun [] run.program := run_keys .gap _ trivial run.fresh
  have hf := fresh_snoc (op:=op) run.fresh (allkeys ▸ top)
  have hl := legal_snoc (a:=a) run.legal (allkeys ▸ admit)
  obtain ⟨rs,cs⟩ := tree_snoc run.program .gap a op
  refine ⟨⟨run.program++[(a,op)],hf,hl,?_,?_,?_,?_,?_⟩⟩
  · simp [List.pairwise_append,run.increasing]; exact fun x op h => recent (x,op) h
  · simpa using sides
  · simp [run.length]
  · rw [rs,shapeOK]
  · rw [cs,run.treeCostOK,costOK]

theorem actual_execution {v : Shape} {l r t c : Nat} (run : OneRun v l r t c) :
    Nonempty (Realization v l r t c) := by
  induction run with
  | start => exact ⟨⟨[],trivial,trivial,List.Pairwise.nil,.empty,rfl,rfl,rfl⟩⟩
  | left _ ih =>
    obtain ⟨prior⟩ := ih
    apply extend_realization prior .pushL _ 1 _ _ trivial _ rfl (.left prior.sides)
    intro a; simp [treeStep,pushLeft,shape,shapes,prior.shapeOK]
  | right _ ih =>
    obtain ⟨prior⟩ := ih
    apply extend_realization prior .pushR _ 1 _ _ trivial _ rfl (.right prior.sides)
    intro a; simp [treeStep,pushRight,shape,shapes,prior.shapeOK]
  | pop _ step ih =>
    obtain ⟨prior⟩ := ih
    have source := physical_right prior.shapeOK step 0
    exact extend_realization prior .popR _ _ _ _ source.2.2
      (fun a => (physical_right prior.shapeOK step a).1) source.2.1 (.pop prior.sides)

theorem prepare_height_program (xs : List Int) :
    ∃ p : Program, Fresh [] p ∧ Legal [] p ∧ p.Pairwise (fun a b => a.1<b.1) ∧
      SideWord (p.map Prod.snd) xs.length 0 ∧ p.length ≤ 7*xs.length ∧
      heightRunCost [] p ≤ 12*xs.length ∧
      shape (build (heightRun [] p)) = shape (build xs) := by
  obtain ⟨t,c,run,tl,cl⟩ := prepare_profile xs
  obtain ⟨pr⟩ := actual_execution run
  refine ⟨pr.program,pr.fresh,pr.legal,pr.increasing,pr.sides,(by rw [pr.length]; exact tl),?_,?_⟩
  · have actual := canonical_cost_run [] pr.program pr.fresh
    change heightRunCost [] pr.program = treeRunCost .gap pr.program at actual
    rw [actual,pr.treeCostOK]; exact cl
  · rw [← canonical_run [] pr.program pr.fresh]
    have v : Valid (treeRun .gap pr.program) := by
      have go : ∀ (p : Program) (t : Tree), Valid t → Fresh (keys t) p → Valid (treeRun t p) := by
        intro p; induction p with
        | nil => exact fun _ vv _ => vv
        | cons row rest ih =>
          obtain ⟨a,op⟩ := row
          intro tree vv ff
          apply ih _ (valid_step op vv ff.1)
          rw [step_keys a op tree vv]; exact ff.2
      exact go _ .gap trivial pr.fresh
    change shape (build (keys (treeRun .gap pr.program)))=_
    rw [build_keys _ v,pr.shapeOK]

end DequePreparation
#print axioms DequePreparation.prepare_height_program
