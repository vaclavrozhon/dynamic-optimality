import Geometry.Preparation
import Geometry.TwoShoreBase

/-! Genuine endpoint preparation across a specified key-rank gap, and
embedding of a short arbitrary epoch into a normalized empty run. -/
namespace DequeTwoShore
open DequeHeights DequeReduction Ghosts DequeNormalization DequePreparation

theorem StackRun.append {s t u : Shores} {a b : List Operation}
    (first : StackRun s a t) (second : StackRun t b u) : StackRun s (a++b) u := by
  induction first with
  | nil => exact second
  | cons row _ ih => exact .cons row (ih second)

theorem StackRun.snoc {s t u : Shores} {w : List Operation} {op : Operation}
    (before : StackRun s w t) (last : StackStep t op u) : StackRun s (w++[op]) u :=
  before.append (.cons last (.nil _))

def flip : Operation → Operation
  | .pushL => .pushR
  | .pushR => .pushL
  | .popL => .popR
  | .popR => .popL

def swap (s : Shores) : Shores := (s.2,s.1)

theorem StackStep.flip {s t : Shores} {op : Operation} (h : StackStep s op t) :
    StackStep (swap s) (DequeTwoShore.flip op) (swap t) := by
  cases h with
  | pushL => exact .pushR _ _
  | pushR => exact .pushL _ _
  | popL => exact .popR _ _
  | popR => exact .popL _ _

theorem StackRun.flip {s t : Shores} {w : List Operation} (h : StackRun s w t) :
    StackRun (swap s) (w.map DequeTwoShore.flip) (swap t) := by
  induction h with
  | nil => exact .nil _
  | cons row _ ih => exact .cons row.flip ih

theorem legal_one {w : List Operation} {l r : Nat} (h : SideWord w l r) :
    StackRun (0,0) w (l,r) := by
  induction h with
  | empty => exact .nil _
  | left _ p => exact p.snoc (.pushL _ _)
  | right _ p => exact p.snoc (.pushR _ _)
  | pop _ p => exact p.snoc (.popR _ _)

/-- Cut a normalizer during its left births and reclassify every key
at the cut as right-born. Every pop in the suffix stays on its own side. -/
theorem birth_cut {w : List Operation} {l r : Nat} (h : SideWord w l r) (u : Nat) (le : u≤l) :
    ∃ a b d, w=a++b ∧ SideWord a u d ∧ StackRun (0,u+d) b (l-u,u+r) := by
  induction h with
  | empty =>
    have z : u=0 := by omega
    subst u; exact ⟨[],[],0,rfl,.empty,.nil _⟩
  | @left w l r parent ih =>
    by_cases eq : u=l+1
    · subst u
      exact ⟨_,[],r,by simp,.left parent,by simp; exact .nil _⟩
    · have prev : u≤l := by omega
      obtain ⟨a,b,d,ws,base,suffix⟩ := ih prev
      refine ⟨a,b++[.pushL],d,by simp [ws,List.append_assoc],base,?_⟩
      have inc : l+1-u=(l-u)+1 := by omega
      rw [inc]; exact suffix.snoc (.pushL _ _)
  | right _ ih =>
    obtain ⟨a,b,d,ws,base,suffix⟩ := ih le
    refine ⟨a,b++[.pushR],d,by simp [ws,List.append_assoc],base,?_⟩
    exact suffix.snoc (.pushR _ _)
  | pop _ ih =>
    obtain ⟨a,b,d,ws,base,suffix⟩ := ih le
    refine ⟨a,b++[.popR],d,by simp [ws,List.append_assoc],base,?_⟩
    exact suffix.snoc (.popR _ _)

end DequeTwoShore

namespace DequeTwoShore
open DequeHeights DequeReduction Ghosts DequeNormalization DequePreparation

abbrev Ops := List Operation
def letters (p : Program) : Ops := p.map Prod.snd

def schedule (a : Int) : Ops → Program
  | [] => []
  | op::ops => (a+1,op)::schedule (a+1) ops

theorem schedule_ops (a : Int) (w : Ops) : letters (schedule a w) = w := by
  induction w generalizing a with
  | nil => rfl
  | cons o w ih => exact congrArg (o::·) (ih (a+1))

theorem schedule_length (a : Int) (w : Ops) : (schedule a w).length=w.length := by
  simpa [letters] using congrArg List.length (schedule_ops a w)

theorem schedule_all (a : Int) (w : Ops) : ∀q∈schedule a w,a<q.1 := by
  induction w generalizing a with
  | nil => simp [schedule]
  | cons op w ih =>
    intro q m
    rcases List.mem_cons.mp m with eq|tail
    · subst q; change a<a+1; omega
    · have h := ih (a+1) q tail; omega

theorem schedule_clock (a : Int) (w : Ops) : (schedule a w).Pairwise (fun s t => s.1<t.1) := by
  induction w generalizing a with
  | nil => exact .nil
  | cons op w ih => exact .cons (schedule_all (a+1) w) (ih _)

theorem from_length (a b : Int) (xs : List Int) : (scanFrom a b xs).length=xs.length := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : b<x <;> simp [scanFrom,h,ih]

theorem scan_length (a : Int) (xs : List Int) : (scan a xs).length=xs.length := by
  cases xs <;> simp [scan,from_length]

theorem from_bound (a b : Int) (xs : List Int) (cap : ∀x∈xs,x≤a) :
    ∀x∈scanFrom a b xs,x≤a := by
  induction xs generalizing b with
  | nil => simp [scanFrom]
  | cons y ys ih =>
    have t : ∀x∈ys,x≤a := fun x m => cap x (.tail _ m)
    by_cases e : b<y
    · simpa [scanFrom,e] using ih y t
    · simpa [scanFrom,e,cap y (by simp)] using ih b t

theorem scan_bound (a : Int) (xs : List Int) (cap : ∀x∈xs,x≤a) : ∀x∈scan a xs,x≤a := by
  cases xs with
  | nil => simp [scan]
  | cons x xs =>
    simpa [scan] using from_bound a x xs (fun y m => cap y (.tail _ m))

theorem step_bound (a : Int) (op : Operation) (xs : List Int) (cap : ∀x∈xs,x≤a) :
    ∀x∈heightStep a op xs,x≤a := by
  cases op with
  | pushL => simpa [heightStep] using cap
  | pushR =>
    intro x m
    rcases List.mem_append.mp m with old|last
    · exact cap x old
    · rw [List.mem_singleton.mp last]; exact Int.le_refl _
  | popL =>
    intro x h; exact scan_bound _ _ cap _ (List.mem_of_mem_tail h)
  | popR =>
    intro x h
    simp only [heightStep,List.mem_reverse] at h
    apply scan_bound _ xs.reverse _ _ (List.mem_of_mem_tail h)
    simpa using cap

theorem schedule_fresh (a : Int) (w : Ops) (xs : List Int) (cap : ∀x∈xs,x≤a) :
    Fresh xs (schedule a w) := by
  induction w generalizing a xs with
  | nil => trivial
  | cons op w ih =>
    have old : ∀x∈xs,x<a+1 := by intro x m; have h:=cap x m; omega
    exact ⟨old,ih (a+1) _ (step_bound (a+1) op xs (fun x m => Int.le_of_lt (old x m)))⟩

theorem schedule_append (a : Int) (u w : Ops) :
    schedule a (u++w) = schedule a u ++ schedule (a+u.length) w := by
  induction u generalizing a with
  | nil => simp [schedule]
  | cons op u ih =>
    have eq : a+1+u.length = a+((u.length+1 : Nat) : Int) := by omega
    simp only [List.cons_append,schedule,ih,List.length_cons,eq]

theorem size_push (a : Int) (op : Operation) (xs : List Int) :
    (heightStep a op xs).length = match op with
      | .pushL | .pushR => xs.length + 1
      | .popL | .popR => xs.length - 1 := by
  cases op <;> simp [heightStep,scan_length]

theorem step_legal_size {s t : Shores} {op : Operation} (row : StackStep s op t)
    (xs : List Int) (size : xs.length = s.1+s.2) (a : Int) :
    LegalOp op xs ∧ (heightStep a op xs).length=t.1+t.2 := by
  cases row <;> simp only [LegalOp,size_push,size, true_and]
  all_goals try omega
  all_goals refine ⟨?_,by omega⟩
  all_goals intro nil; subst xs; simp at size <;> omega

theorem stacked_size {s t : Shores} {w : Ops} (word : StackRun s w t)
    (p : Program) (ops : letters p=w) (xs : List Int) (size : xs.length=s.1+s.2) :
    Legal xs p ∧ (heightRun xs p).length=t.1+t.2 := by
  induction word generalizing p xs with
  | nil =>
    cases p with
    | nil => exact ⟨trivial,size⟩
    | cons => simp [letters] at ops
  | @cons s t u op w row _ ih =>
    cases p with
    | nil => simp [letters] at ops
    | cons head rest =>
      obtain ⟨a,actual⟩ := head
      change actual :: letters rest = op :: w at ops
      have tailEq := (List.cons.inj ops).2
      have rowEq := (List.cons.inj ops).1
      subst op
      obtain ⟨leg,len⟩ := step_legal_size row xs size a
      obtain ⟨restLegal,finalSize⟩ := ih rest tailEq _ len
      exact ⟨⟨leg,restLegal⟩,finalSize⟩

theorem tree_run_valid (p : Program) (t : Tree) (v : Valid t) (f : Fresh (keys t) p) :
    Valid (treeRun t p) := by
  induction p generalizing t with
  | nil => exact v
  | cons row rest ih =>
    obtain ⟨a,op⟩ := row
    apply ih _ (valid_step op v f.1)
    rw [step_keys a op t v]; exact f.2

def state (xs : List Int) : Shape := shape (build xs)

theorem state_of_run (xs : List Int) (p : Program) (f : Fresh xs p) :
    state (heightRun xs p) = shape (treeRun (build xs) p) := by
  have v := tree_run_valid p (build xs) (valid_build xs) (by simpa using f)
  rw [state,←canonical_run xs p f,build_keys _ v]

theorem tree_same_ops {t u : Tree} (p q : Program) (eq : letters p=letters q) (old : shape t=shape u) :
    treeRunCost t p = treeRunCost u q ∧ shape (treeRun t p) = shape (treeRun u q) := by
  induction p generalizing q t u with
  | nil =>
    cases q with
    | nil => exact ⟨rfl,old⟩
    | cons => simp [letters] at eq
  | cons head rest ih =>
    cases q with
    | nil => simp [letters] at eq
    | cons hd tail =>
      obtain ⟨a,op⟩ := head
      obtain ⟨b,k⟩ := hd
      obtain ⟨rfl,ops⟩ := List.cons.inj eq
      obtain ⟨cost,shapeEnd⟩ := ih tail ops (same_step a b op old)
      refine ⟨?_,shapeEnd⟩
      simp [treeRunCost,cost,same_cost op old]

theorem replay_ops (xs ys : List Int) (p q : Program) (fp : Fresh xs p) (fq : Fresh ys q)
    (ops : letters p=letters q) (ini : state xs=state ys) :
    heightRunCost xs p = heightRunCost ys q ∧ state (heightRun xs p) = state (heightRun ys q) := by
  rw [canonical_cost_run xs p fp,canonical_cost_run ys q fq,state_of_run xs p fp,state_of_run ys q fq]
  exact tree_same_ops p q ops ini

mutual
  theorem compatible_mirror : ∀ t u : Tree, shape t=shape u → shape (mirror t)=shape (mirror u)
    | .gap,.gap,_ => rfl
    | .gap,.branch _ _ _ _,x => by contradiction
    | .branch _ _ _ _,.gap,x => by contradiction
    | .branch h a b cs,.branch e x y ds,eq => by
      obtain ⟨p,q,r⟩ := View.branch.inj eq
      have pa := compatible_mirror a x p
      have pb := compatible_mirror b y q
      have pc := compatible_children cs ds r
      have same :
          (((mirrorChildren cs).reverse ++ [mirror b,mirror a]).map shape) =
          (((mirrorChildren ds).reverse ++ [mirror y,mirror x]).map shape) := by
        simp [List.map_reverse,pa,pb,pc]
      have one := pack_shape_join h ((mirrorChildren cs).reverse++[mirror b,mirror a]) (by simp)
      have two := pack_shape_join e ((mirrorChildren ds).reverse++[mirror y,mirror x]) (by simp)
      rw [same] at one
      exact Option.some.inj (one.symm.trans two)
  theorem compatible_children : ∀ cs ds : Children, shapes cs=shapes ds →
      (mirrorChildren cs).map shape=(mirrorChildren ds).map shape
    | .nil,.nil,_ => rfl
    | .nil,.cons _ _,h => by contradiction
    | .cons _ _,.nil,h => by contradiction
    | .cons x xs,.cons y ys,h => by
      obtain ⟨a,b⟩ := List.cons.inj h
      simp [mirrorChildren,compatible_mirror x y a,compatible_children xs ys b]
end

theorem build_reverse (xs : List Int) : build xs.reverse=mirror (build xs) := by
  have h := build_keys (mirror (build xs)) (valid_mirror _ (valid_build xs))
  rw [mirror_keys,keys_build] at h
  exact h

theorem state_reverse {xs ys : List Int} (eq : state xs=state ys) : state xs.reverse=state ys.reverse := by
  simp [state,build_reverse,compatible_mirror _ _ eq]

def flipDates (p : Program) : Program := p.map (fun row => (row.1,flip row.2))

theorem flip_letters (p : Program) : letters (flipDates p)=(letters p).map flip := by
  simp [letters, flipDates,List.map_map,Function.comp_def]

theorem flip_step (a : Int) (op : Operation) (xs : List Int) :
    heightStep a (flip op) xs.reverse=(heightStep a op xs).reverse := by
  cases op <;> simp [heightStep,flip,List.reverse_cons]

theorem flip_run (p : Program) (xs : List Int) :
    heightRun xs.reverse (flipDates p)=(heightRun xs p).reverse := by
  induction p generalizing xs with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨a,op⟩ := row
    change heightRun (heightStep a (flip op) xs.reverse) (flipDates rest)=_
    rw [flip_step]; exact ih _

theorem flip_fresh (p : Program) (xs : List Int) (fp : Fresh xs p) : Fresh xs.reverse (flipDates p) := by
  induction p generalizing xs with
  | nil => trivial
  | cons row rest ih =>
    obtain ⟨a,op⟩ := row
    refine ⟨by simpa using fp.1,?_⟩
    change Fresh (heightStep a (flip op) xs.reverse) (flipDates rest)
    rw [flip_step]; exact ih _ fp.2

end DequeTwoShore

namespace DequeTwoShore
open DequeHeights DequeReduction Ghosts DequeNormalization DequePreparation

theorem run_append (xs : List Int) (p q : Program) :
    heightRun xs (p++q) = heightRun (heightRun xs p) q ∧
    heightRunCost xs (p++q) = heightRunCost xs p + heightRunCost (heightRun xs p) q := by
  induction p generalizing xs with
  | nil => simp [heightRun,heightRunCost]
  | cons row rest ih =>
    obtain ⟨a,op⟩ := row
    obtain ⟨x,y⟩ := ih (heightStep a op xs)
    simp [heightRun,heightRunCost,x,y,Nat.add_assoc]

theorem split_fresh (p q : Program) (xs : List Int) (hf : Fresh xs (p++q)) :
    Fresh xs p ∧ Fresh (heightRun xs p) q := by
  induction p generalizing xs with
  | nil => exact ⟨trivial,hf⟩
  | cons row rest ih =>
    obtain ⟨a,op⟩ := row
    obtain ⟨x,y⟩ := ih (heightStep a op xs) hf.2
    exact ⟨⟨hf.1,x⟩,y⟩

abbrev fromEmpty (w : Ops) : Program := schedule 0 w
abbrev snapshot (w : Ops) : List Int := heightRun [] (fromEmpty w)

theorem fresh_empty (w : Ops) : Fresh [] (fromEmpty w) := schedule_fresh _ _ _ (by simp)

theorem snapshot_append (w s : Ops) :
    snapshot (w++s)=heightRun (snapshot w) (schedule w.length s) ∧
    heightRunCost [] (fromEmpty (w++s)) =
      heightRunCost [] (fromEmpty w)+heightRunCost (snapshot w) (schedule w.length s) ∧
    Fresh (snapshot w) (schedule w.length s) := by
  have eq : fromEmpty (w++s)=fromEmpty w ++ schedule w.length s := by simp [fromEmpty,schedule_append]
  have ⟨a,b⟩ := run_append [] (fromEmpty w) (schedule w.length s)
  have f:=fresh_empty (w++s)
  rw [eq] at f
  refine ⟨?_,?_,(split_fresh _ _ _ f).2⟩
  · change heightRun [] (fromEmpty (w++s))=_
    rw [eq]; exact a
  · rw [eq]; exact b

theorem snapshot_transfer (a b rest : Ops) (start : state (snapshot a)=state (snapshot b)) :
    state (snapshot (a++rest))=state (snapshot (b++rest)) := by
  obtain ⟨xa,_,fa⟩ := snapshot_append a rest
  obtain ⟨xb,_,fb⟩ := snapshot_append b rest
  rw [xa,xb]
  exact (replay_ops _ _ _ _ fa fb (by simp [schedule_ops]) start).2

theorem StackRun.movement {s t : Shores} {w : Ops} (h : StackRun s w t) :
    t.1+s.2 ≤ s.1+t.2+w.length ∧ t.1+t.2 ≤ s.1+s.2+w.length := by
  induction h with
  | nil => simp
  | cons row _ ih =>
    rcases ih with ⟨a,b⟩
    cases row <;> simp at a b ⊢ <;> omega

theorem scheduled_copy (p : Program) (fresh : Fresh [] p) :
    state (snapshot (letters p))=state (heightRun [] p) :=
  (replay_ops [] [] _ _ (fresh_empty _) fresh (schedule_ops ..) rfl).2

theorem flip_empty (p : Program) : heightRun [] (flipDates p)=(heightRun [] p).reverse := by
  exact flip_run p []

theorem prepare_gap (xs : List Int) (u : Nat) (hu : u≤xs.length) :
    ∃ w : Ops, StackRun (0,0) w (xs.length-u,u) ∧ w.length≤35*xs.length ∧
      state (snapshot w) = state xs := by
  obtain ⟨p,pf,_,_,side,small,_,wanted⟩ := prepare_height_program xs
  obtain ⟨a,b,d,word,first,last⟩ := birth_cut side u hu
  change letters p=a++b at word
  have sA := (stacked_size (legal_one first) (fromEmpty a) (schedule_ops ..) [] (by simp)).2
  change (snapshot a).length=u+d at sA
  have boundA := (legal_one first).movement.2
  have boundB := last.movement.1
  have lengths : p.length=a.length+b.length := by simpa [letters] using congrArg List.length word
  have middle : (snapshot a).length≤4*xs.length := by simp at boundA boundB; omega
  obtain ⟨q,qf,_,_,qside,qsmall,_,qshape⟩ := prepare_height_program (snapshot a).reverse
  have reflected := (legal_one qside).flip
  let w₀ := letters (flipDates q)
  have wops : w₀=(letters q).map flip := flip_letters q
  have qclock : Fresh [] (flipDates q) := flip_fresh q [] qf
  have wstate : state (snapshot w₀)=state (snapshot a) := by
    have eq : state (heightRun [] q)=state (snapshot a).reverse := qshape
    have rev := state_reverse eq
    rw [List.reverse_reverse] at rev
    exact (scheduled_copy _ qclock).trans (by rw [flip_empty]; exact rev)
  have upper : StackRun (0,0) w₀ (0,u+d) := by
    simpa [wops,letters,swap,sA] using reflected
  refine ⟨w₀++b,?_,?_,?_⟩
  · simpa using upper.append last
  · have n₀ : w₀.length=q.length := by simp [w₀,letters,flipDates]
    simp only [List.length_reverse] at qsmall
    simp only [List.length_append,n₀]
    omega
  · have stateW : state (snapshot (a++b))=state xs := by
      rw [←word]; exact (scheduled_copy p pf).trans wanted
    exact (snapshot_transfer w₀ a b wstate).trans stateW

end DequeTwoShore
#print axioms DequeTwoShore.prepare_gap

namespace DequeTwoShore
open DequeHeights DequeReduction Ghosts DequeNormalization DequePreparation

theorem admit_one (l r : Nat) (hl : 0<l) (hr : 0<r) (op : Operation) :
    ∃ a b, StackStep (l,r) op (a,b) ∧ l≤a+1 ∧ r≤b+1 := by
  cases op with
  | pushL => exact ⟨_,_,.pushL _ _,by omega,by omega⟩
  | pushR => exact ⟨_,_,.pushR _ _,by omega,by omega⟩
  | popL =>
    cases l with
    | zero => omega
    | succ l => exact ⟨_,_,.popL _ _,by omega,by omega⟩
  | popR =>
    cases r with
    | zero => omega
    | succ r => exact ⟨_,_,.popR _ _,by omega,by omega⟩

theorem short_run (w : Ops) (l r : Nat) (hl : w.length≤l) (hr : w.length≤r) :
    ∃ a b, StackRun (l,r) w (a,b) := by
  induction w generalizing l r with
  | nil => exact ⟨l,r,.nil _⟩
  | cons op rest ih =>
    simp only [List.length_cons] at hl hr
    obtain ⟨nl,nr,step,lft,rgt⟩ := admit_one l r (by omega) (by omega) op
    obtain ⟨a,b,run⟩ := ih nl nr (by omega) (by omega)
    exact ⟨a,b,.cons step run⟩

def drain (l r : Nat) : Ops := List.replicate l .popL ++ List.replicate r .popR

theorem drain_word (l r : Nat) : StackRun (l,r) (drain l r) (0,0) := by
  have left (l : Nat) : StackRun (l,r) (List.replicate l .popL) (0,r) := by
    induction l with
    | zero => exact .nil _
    | succ n ih => exact .cons (.popL _ _) ih
  have right (r : Nat) : StackRun (0,r) (List.replicate r .popR) (0,0) := by
    induction r with
    | zero => exact .nil _
    | succ n ih => exact .cons (.popR _ _) ih
  exact (left l).append (right r)

theorem arbitrary_epoch (C : Nat) (bound : NormalizedBound C) (xs : List Int) (p : Program)
    (fresh : Fresh xs p) (_ : Legal xs p) (_ : 8≤xs.length) (short : p.length≤xs.length/4) :
    heightRunCost xs p ≤ (37*C)*xs.length := by
  let k := xs.length
  let u := k/2
  have hu : u≤xs.length := by dsimp [u,k]; omega
  obtain ⟨w,startingRun,pn,matchState⟩ := prepare_gap xs u hu
  let e := letters p
  have el : e.length=p.length := by simp [e,letters]
  have e_left : e.length≤k-u := by dsimp [k,u] at *; omega
  have e_right : e.length≤u := by dsimp [k,u] at *; omega
  obtain ⟨a,b,middle⟩ := short_run e (k-u) u e_left e_right
  have grow := middle.movement.2
  change a+b ≤ (k-u)+u+e.length at grow
  have closed := (startingRun.append middle).append (drain_word a b)
  let full := (w++e)++drain a b
  have fullSize : (fromEmpty full).length ≤ 37*xs.length := by
    rw [schedule_length]
    simp only [full,List.length_append,drain,List.length_replicate]
    dsimp [k,u] at grow; omega
  have labels : letters (fromEmpty full)=full := schedule_ops .. 
  have actualLegal := (stacked_size closed (fromEmpty full) labels [] (by simp)).1
  have global := bound (fromEmpty full) (fresh_empty _) actualLegal (schedule_clock 0 full)
      (by change StackRun _ (letters _) _; rw [labels]; exact closed)
  obtain ⟨_,prefixCost,middleFresh⟩ := snapshot_append w e
  obtain ⟨middleCost,_⟩ := replay_ops (snapshot w) xs (schedule w.length e) p middleFresh fresh
    (schedule_ops ..) matchState
  obtain ⟨_,drainCost,_⟩ := snapshot_append (w++e) (drain a b)
  have inner : heightRunCost xs p ≤ heightRunCost [] (fromEmpty full) := by
    change _ ≤ heightRunCost [] (fromEmpty ((w++e)++drain a b))
    rw [drainCost,prefixCost,middleCost]; omega
  calc
    heightRunCost xs p ≤ heightRunCost [] (fromEmpty full) := inner
    _ ≤ C*(fromEmpty full).length := global
    _ ≤ C*(37*xs.length) := Nat.mul_le_mul_left C fullSize
    _ = (37*C)*xs.length := by simp [Nat.mul_comm,Nat.mul_left_comm]

end DequeTwoShore
#print axioms DequeTwoShore.arbitrary_epoch
