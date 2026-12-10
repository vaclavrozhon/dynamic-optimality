import SplayLaminar.ArmWord
import Mathlib.Tactic

/-! Reduction of a variable-width physical arm to the dated one-sided
forest process. A far excursion pays its actual visited prefix. Passive
minimum splices use one operation regardless of their depth. A genuine
minimum with nonempty matching pays one operation plus its true singles. -/
namespace SplayLaminar.ArmWord
open DequeSplay DequeSplay.Tree DequeSplay.Forest DequeSplay.Relaxed
open DequeSplay.RightCompiler DequeSplay.RootPreparation Finset Classical
noncomputable section

inductive Action : Tree→Tree→Nat→Nat→Prop
  | near (m : NearMatch) : Action m.before m.after (1+if m.pairs=0 then 0 else m.singles) m.pairs
  | far (m : Matching) : Action m.before m.after m.volume 0

inductive History : Tree→Tree→Nat→Nat→Prop
  | nil (s : Tree) : History s s 0 0
  | next {s t u p q v w} : Action s t p v → History t u q w → History s u (p+q) (v+w)

theorem Action.size {s t : Tree} {p v : Nat} (a : Action s t p v) :
    t.inorder.length ≤ s.inorder.length := by
  cases a with
  | near m=>rw [m.inorder];simp
  | far m=>rw [m.after_keys]

theorem History.size {s t : Tree} {p v : Nat} (h : History s t p v) :
    t.inorder.length ≤ s.inorder.length := by
  induction h with
  | nil => rfl
  | next a _ ih => exact ih.trans a.size

theorem History.append {s t u : Tree} {p q v w : Nat} (h : History s t p v) (k : History t u q w) :
    History s u (p+q) (v+w) := by
  induction h with
  | nil => simpa using k
  | next a _ ih => simpa only [Nat.add_assoc] using History.next a (ih k)

theorem vol_size (m : Matching) : m.volume ≤ m.before.inorder.length := by
  induction m <;> simp_all [Matching.volume,Matching.before,Tree.inorder] <;> omega

theorem native_events {s t : Tree} {ops : List Op} (h : NativeRun s ops t) :
    ∃w,Run 1 s w t ∧ w.length=ops.length ∧ wordMeter w ≤ w.length := by
  obtain ⟨w,run,act,_⟩ := of_native (q:=1) le_rfl h
  exact ⟨w,run,by simpa only [List.length_map] using congrArg List.length act,meter_word1 run⟩

theorem far_events (m : Matching) (pad : Nat) (fits : m.before.inorder.length ≤ pad) :
    ∃w,Run 1 (raised pad m.before) w (raised pad m.after) ∧ w.length ≤ 4*m.volume ∧ wordMeter w ≤ w.length := by
  cases m with
  | done t => exact ⟨[],.nil _,by simp [Matching.volume],by simp [wordMeter]⟩
  | single a A m =>
    have cap : m.volume ≤ pad := by
      have size:=vol_size m
      simp [Matching.before,Tree.inorder] at fits
      omega
    let v:=m.raise pad
    have gap := (above_raised pad (.node a A m.before)).lower cap
    have raw := v.compiled 0 (pad+a) (raised pad A) (by simpa [v,raised] using gap)
    obtain ⟨w,run,len,wide⟩:=native_events raw
    refine ⟨w,by simpa [v,Matching.before,Matching.after,raised] using run,?_,wide⟩
    rw [len,Matching.length_compile,Matching.volume_raise]
    simp [Matching.volume]
  | pair a A b B m =>
    have cap : m.volume ≤ pad := by
      have size:=vol_size m
      simp [Matching.before,Tree.inorder] at fits
      omega
    let v:=m.raise pad
    have gap:=(above_raised pad (.node a A (.node b B m.before))).lower cap
    have raw:=v.root_pair 0 (pad+a) (pad+b) (raised pad A) (raised pad B) (by simpa [v,raised] using gap)
    obtain ⟨w,run,len,wide⟩:=native_events raw
    refine ⟨w,by simpa [v,Matching.before,Matching.after,raised] using run,?_,wide⟩
    rw [len,List.length_cons,Matching.length_compile,Matching.volume_raise]
    simp [Matching.volume]

theorem Action.compile {s t : Tree} {p v : Nat} (a : Action s t p v) (pad : Nat) (pos : 1 ≤ pad)
    (fits : s.inorder.length ≤ pad) :
    ∃w,Run pad (raised pad s) w (raised pad t) ∧ v ≤ fees w ∧ w.length+wordMeter w ≤ 8*p := by
  cases a with
  | near m =>
    let z:=m.raise pad
    have legal : (Event.near z).Legal pad := by
      change (m.raise pad).singles ≤ pad
      rw [m.raise_singles]
      exact m.singles_le_size.trans fits
    have run : Run pad z.before [.near z] z.after := .cons legal (.nil _)
    refine ⟨[.near z],by simpa [z] using run,?_,?_⟩
    · simp [fees,Event.links,z]
    · simp only [wordMeter,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_singleton,Nat.add_zero,near_meter]
      simp only [z,m.raise_pairs,m.raise_singles]
      omega
  | far m =>
    obtain ⟨w,run,len,bill⟩:=far_events m pad fits
    exact ⟨w,run.widen pos,Nat.zero_le _,by omega⟩

theorem History.compile {s t : Tree} {p v : Nat} (h : History s t p v) (pad : Nat) (pos : 1 ≤ pad)
    (fits : s.inorder.length ≤ pad) :
    ∃w,Run pad (raised pad s) w (raised pad t) ∧ v ≤ fees w ∧ w.length+wordMeter w ≤ 8*p := by
  induction h with
  | nil => exact ⟨[],.nil _,Nat.zero_le _,by simp [wordMeter]⟩
  | next a _ ih =>
    obtain ⟨v,r,pay,sz⟩:=a.compile pad pos fits
    obtain ⟨w,q,bill,cap⟩:=ih (a.size.trans fits)
    refine ⟨v++w,r.append q,?_,?_⟩
    · rw [fees_append];omega
    · rw [List.length_append,wordMeter_append];omega

theorem drain_word (t : Tree) : NativeRun t (t.inorder.map Op.pop) .nil := by
  generalize eq : t.inorder=w
  induction w generalizing t with
  | nil =>
    cases t with
    | nil => exact .nil _
    | node a l r => simp [Tree.inorder] at eq
  | cons x xs ih =>
    have first : t.minKey=some x := by rw [minKey_inorder,eq];rfl
    have tail := (List.cons.inj ((min_pop_inorder first).symm.trans eq)).2
    exact .cons (.pop first) (ih _ tail)

theorem History.bound {C : Nat} (primitive : Summable C) {s t : Tree} {p f : Nat}
    (h : History s t p f) (sorted : s.Ordered) : f ≤ 8*C*(s.inorder.length+p) := by
  let pad:=s.inorder.length+1
  have pos : 1 ≤ pad := by dsimp [pad];omega
  obtain ⟨mid,run,work,used⟩:=h.compile pad pos (Nat.le_succ _)
  have order : (raised pad s).Ordered := by
    change (raised pad s).inorder.Pairwise (·<·)
    rw [inorder_raised,List.pairwise_map]
    exact sorted.imp (by intro a b lt;omega)
  obtain ⟨v,prepare,_,_,len⟩:=RootPreparation.exists_run _ order
  obtain ⟨pre,begin,prelen,prebill⟩:=native_events prepare
  obtain ⟨post,finish,postlen,postbill⟩:=native_events (drain_word (raised pad t))
  have joined:=((begin.widen pos).append run).append (finish.widen pos)
  have raw:=raw_bound primitive joined
  have size:=h.size
  rw [List.length_map,inorder_raised,List.length_map] at postlen
  rw [inorder_raised,List.length_map] at len
  rw [fees_append,fees_append,List.length_append,List.length_append,wordMeter_append,wordMeter_append] at raw
  have short : pre.length + mid.length + post.length + (wordMeter pre + wordMeter mid + wordMeter post)
       ≤  8*(s.inorder.length+p) := by omega
  calc
    f  ≤  fees pre+fees mid+fees post := by omega
    _  ≤  _ := raw
    _  ≤  C*(8*(s.inorder.length+p)) := Nat.mul_le_mul_left _ short
    _ = _ := by ring

#print axioms History.compile
#print axioms History.bound
end
end SplayLaminar.ArmWord
