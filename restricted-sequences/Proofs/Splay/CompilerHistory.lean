import Splay.CompilerLift

/-! Composition of the two right-spine gadgets in a single ordinary min-pop
arm. The source relation records the four physical cases after projecting to
a deleted range. Indices are genuine admissions, genuine removals, consumed
right-spine edges, and the genuine pair cost, respectively. -/
namespace DequeSplay.RightCompiler
open Tree RootPreparation

inductive Row : Tree → Tree → Nat → Nat → Nat → Nat → Prop
  | quiet (t : Tree) : Row t t 0 0 0 0
  | push {x : Nat} {t : Tree} (small : ∀y∈t.inorder,x<y) :
      Row t (.node x .nil t) 1 0 0 0
  | pop {x : Nat} {t : Tree} (min : t.minKey=some x) :
      Row t t.pop 0 1 0 (Op.nativePairs t (.pop x))
  | matchTail (a : Nat) (A : Tree) (m : Matching) (short : m.volume≤3*m.pairs) :
      Row (.node a A m.before) (.node a A m.after) 0 0 m.pairs 0
  | matchRoot (a b : Nat) (A B : Tree) (m : Matching) (short : m.volume≤3*(m.pairs+1)) :
      Row (.node a A (.node b B m.before)) (.node b (.node a A B) m.after) 0 0 (m.pairs+1) 0
  | sheltered (a z : Nat) (A Z R : Tree) (xs : List (Nat×Tree)) :
      Row (.node a A (Sheltered.chain xs (.node z Z R))) (.node z (.node a A (Sheltered.chain xs Z)) R)
        0 0 (xs.length+1) 0

namespace Matching
theorem after_keys (m : Matching) : m.after.inorder=m.before.inorder := by
  induction m <;> simp_all [before,after,inorder,List.append_assoc]
end Matching

namespace Sheltered
theorem keys_chain (xs : List (Nat×Tree)) (t : Tree) :
    (chain xs t).inorder=(chain xs .nil).inorder++t.inorder := by
  induction xs with
  | nil => simp [chain,inorder]
  | cons head xs ih => obtain ⟨b,B⟩:=head; simp [chain,inorder,ih,List.append_assoc]
end Sheltered

theorem Row.inventory {t s i j k fee} (h : Row t s i j k fee) :
    s.inorder.length+j=t.inorder.length+i := by
  cases h with
  | quiet => rfl
  | push => simp [inorder]
  | pop min => rw [Tree.min_pop_inorder min];simp
  | matchTail _ _ m _ => simp [inorder,m.after_keys]
  | matchRoot _ _ _ _ m _ => simp [inorder,m.after_keys]
  | sheltered a z A Z R xs =>
    simp only [inorder,List.length_append,List.length_cons]
    rw [Sheltered.keys_chain xs Z,Sheltered.keys_chain xs (.node z Z R)]
    simp [inorder];omega

theorem Row.ledger {t s i j k fee} (h : Row t s i j k fee) :
    rightDepth s+k≤rightDepth t+i+j := by
  cases h with
  | quiet => simp
  | push => simp [rightDepth]
  | pop => simpa using pop_depth _
  | matchTail _ _ m _ => have := m.drops;simp [rightDepth];omega
  | matchRoot _ _ _ _ m _ => have := m.drops;simp [rightDepth];omega
  | sheltered a z A Z R xs => simpa using Nat.le_of_eq (Sheltered.drops xs a z A Z R)

private theorem Matching.only_mins (m : Matching) (base a x : Nat) :
    Op.pushMax x∉m.compile base a := by
  induction m generalizing a <;> simp_all [Matching.compile]

private theorem Sheltered.only_mins (xs : List (Nat×Tree)) (base a z x : Nat) :
    Op.pushMax x∉Sheltered.compile xs base a z := by
  induction xs generalizing a with
  | nil => simp [Sheltered.compile]
  | cons head xs ih => obtain ⟨b,B⟩:=head;simp [Sheltered.compile,ih]

theorem Row.compile {t s i j k fee} (h : Row t s i j k fee) (p : Nat) (cap : 3*k≤p) :
    ∃w, NativeRun (raised p t) w (raised p s) ∧ w.length≤i+j+13*k ∧
      fee≤nativeCost (raised p t) w ∧ (∀x,Op.pushMax x ∉ w) := by
  cases h with
  | quiet t => exact ⟨[],.nil _,by decide,Nat.zero_le _,by simp⟩
  | @push x t sm =>
    have lo : ∀v∈(raised p t).inorder,p+x<v := by
      intro v mv
      rw [inorder_raised] at mv
      obtain ⟨y,hy,rfl⟩:=List.mem_map.mp mv
      have := sm y hy;omega
    exact ⟨[.push (p+x)],(NativeStep.push lo).singleton,by simp,Nat.zero_le _,by simp⟩
  | @pop x t min =>
    have min':(raised p t).minKey=some (p+x) := by simp [min]
    refine ⟨[.pop (p+x)],?_,by simp,?_,by simp⟩
    · rw [←pop_raised]
      exact (NativeStep.pop min').singleton
    · simp [nativeCost,same_pop_pairs]
  | matchTail a A m sm =>
    let m':=m.raise p
    have fresh := (above_raised p (.node a A m.before)).lower (show m.volume≤p by omega)
    have run := m'.compiled 0 (p+a) (raised p A) (by simpa [m',raised] using fresh)
    refine ⟨m'.compile 0 (p+a),?_,?_,Nat.zero_le _,m'.only_mins 0 (p+a)⟩
    · simpa [m',raised] using run
    · simp [m',Matching.length_compile];omega
  | matchRoot a b A B m sm =>
    let m':=m.raise p
    have fresh := (above_raised p (.node a A (.node b B m.before))).lower (show m.volume≤p by omega)
    have run := m'.root_pair 0 (p+a) (p+b) (raised p A) (raised p B) (by simpa [m',raised] using fresh)
    refine ⟨.shift (p+b)::m'.compile 0 (p+b),?_,?_,Nat.zero_le _,by simp [Matching.only_mins]⟩
    · simpa [m',raised] using run
    · simp [m',Matching.length_compile];omega
  | sheltered a z A Z R xs =>
    let ys:=xs.map (Sheltered.raiseFrame p)
    have fresh := (above_raised p (.node a A (Sheltered.chain xs (.node z Z R)))).lower (show xs.length≤p by omega)
    have cc : Sheltered.chain ys (.node (p+z) (raised p Z) (raised p R)) =
        raised p (Sheltered.chain xs (.node z Z R)) := by simpa only [ys,raised] using Sheltered.chain_raise p xs (.node z Z R) 
    have run := Sheltered.compiled ys 0 (p+a) (p+z) (raised p A) (raised p Z) (raised p R)
      (by simpa [ys,cc,raised] using fresh)
    refine ⟨Sheltered.compile ys 0 (p+a) (p+z),?_,?_,Nat.zero_le _,Sheltered.only_mins ys 0 (p+a) (p+z)⟩
    · simpa only [cc,Sheltered.chain_raise,ys,raised] using run
    · simp [ys,Sheltered.length_compile];omega

inductive History : Tree → Tree → Nat → Nat → Nat → Nat → Prop
  | nil (t : Tree) : History t t 0 0 0 0
  | cons {s t u i j k f i' j' k' f'} :
    Row s t i j k f → History t u i' j' k' f' → History s u (i+i') (j+j') (k+k') (f+f')

theorem History.inventory {s t i j k f} (h : History s t i j k f) :
    t.inorder.length+j=s.inorder.length+i := by
  induction h with
  | nil => simp
  | cons row _ ih => have := row.inventory;omega

theorem History.ledger {s t i j k f} (h : History s t i j k f) :
    rightDepth t+k≤rightDepth s+i+j := by
  induction h with
  | nil => simp
  | cons row _ ih => have := row.ledger;omega

theorem History.compile {s t i j k fee} (h : History s t i j k fee) (p : Nat) (capacity : 3*k≤p) :
    ∃w, NativeRun (raised p s) w (raised p t) ∧ w.length≤i+j+13*k ∧
      fee≤nativeCost (raised p s) w ∧ (∀x,Op.pushMax x ∉ w) := by
  induction h with
  | nil t => exact ⟨[],.nil _,by decide,Nat.zero_le _,by simp⟩
  | cons row _ ih =>
    obtain ⟨w,wRun,wSize,wCost,wPure⟩:=row.compile p (by omega)
    obtain ⟨v,vRun,vSize,vCost,vPure⟩:=ih (by omega)
    refine ⟨w++v,wRun.append vRun,?_,?_,by simp [wPure,vPure]⟩
    · rw [List.length_append];omega
    · rw [wRun.cost_append];omega

theorem compile_emptying {s i j k fee} (ord : s.Ordered) (h : History s .nil i j k fee) :
    ∃w, NativeRun .nil w .nil ∧ w.length≤29*j ∧ fee≤nativeCost .nil w ∧ (∀x,Op.pushMax x ∉ w) := by
  let p:=3*k
  obtain ⟨w,run,short,pays,minW⟩:=h.compile p (Nat.le_refl _)
  have sorted : (raised p s).Ordered := by
    change (raised p s).inorder.Pairwise (·<·)
    rw [inorder_raised,List.pairwise_map]
    exact ord.imp (by intro a b hab;omega)
  obtain ⟨q,prep,allQ,_,sizePrep⟩:=RootPreparation.exists_run (raised p s) sorted
  refine ⟨q++w,prep.append run,?_,?_,?_⟩
  · have keys:=h.inventory
    have ledger:=h.ledger
    have depth:=depth_le s
    simp [Tree.inorder,rightDepth] at keys ledger
    rw [inorder_raised,List.length_map] at sizePrep
    rw [List.length_append];omega
  · rw [prep.cost_append];omega
  · intro x mem
    rcases List.mem_append.mp mem with qh|wh
    · exact allQ (.pushMax x) qh
    · exact minW x wh
end DequeSplay.RightCompiler
