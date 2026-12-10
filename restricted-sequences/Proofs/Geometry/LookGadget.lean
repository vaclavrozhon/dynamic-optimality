import Geometry.TwoShore

/-! Freshly attach a real left endpoint together with colder, mutually tied
keys reserved for later nonremoving endpoint queries. Only ordinary endpoint
updates occur. The symmetric right-end gadget follows by reflection. -/
namespace DequeLooks
open DequeHeights DequeReduction DequeTwoShore

private def rise (a : Int) : Nat → List Int
  | 0 => []
  | n+1 => a::rise (a+1) n

private theorem push_run (a : Int) (n : Nat) (xs : List Int) :
    heightRun xs (schedule a (List.replicate n .pushL))=(rise (a+1) n).reverse++xs := by
  induction n generalizing a xs with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,schedule,heightRun,heightStep,rise,ih,List.append_assoc]

private theorem cold_pass (s b : Int) (xs ys : List Int) (cap : ∀x∈xs,x≤b) :
    scanFrom s b (xs++ys)=xs++scanFrom s b ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := cap x List.mem_cons_self
    simp [scanFrom,show ¬b<x by omega,ih (fun z m=>cap _ (List.mem_cons_of_mem _ m))]

private theorem rise_scan (s a b : Int) (n : Nat) (below : b<a) :
    scanFrom s b (rise a n)=List.replicate n s := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp [rise,scanFrom,below,List.replicate_succ,ih (a+1) a (by omega)]

def proxyBirth (n : Nat) : List Operation :=
  [.pushR,.pushR] ++ List.replicate (n+1) .pushL ++ [.popR,.popR]

theorem proxyBirth_length (n : Nat) : (proxyBirth n).length=n+5 := by simp [proxyBirth]

/-- Starting below or at a, the two guard rows leave the old dictionary
intact. The virtual real birth date is a+n+5; its n auxiliary copies
all have the immediately preceding height. -/
theorem proxyBirth_state (xs : List Int) (a : Int) (n : Nat) (cap : ∀x∈xs,x≤a) :
    heightRun xs (schedule a (proxyBirth n))=
      List.replicate n (a+(n:Int)+4)++(a+(n:Int)+5)::xs := by
  let g₁ := a+1
  let g₂ := a+1+1
  let t := a+(n:Int)+4
  have cap₂ : ∀x∈(g₁::xs.reverse),x≤g₂ := by
    intro x hx
    rcases List.mem_cons.mp hx with h|h
    · rw [h]; dsimp [g₁,g₂]; omega
    · have := cap x (List.mem_reverse.mp h); dsimp [g₂]; omega
  have cap₁ : ∀x∈xs.reverse,x≤g₁ := by
    intro x hx; have := cap x (List.mem_reverse.mp hx); dsimp [g₁]; omega
  have stamp : a+1+1+(↑(List.replicate (n+1) Operation.pushL).length : Int)=t-1 := by
    simp [t]; omega
  have xlo : g₁<t := by dsimp [g₁,t]; omega
  have old := cold_pass t g₂ (g₁::xs.reverse) (rise (a+1+1+1) (n+1)) cap₂
  have allstamped := rise_scan t (a+1+1+1) g₂ (n+1) (by dsimp [g₂]; omega)
  have allcold := cold_pass (t+1) g₁ xs.reverse (List.replicate (n+1) t) cap₁
  have tied : scanFrom (t+1) t (List.replicate n t)=List.replicate n t :=
    scanFrom_le (t+1) t (List.replicate n t) (fun x mem=>by have := (List.mem_replicate.mp mem).2; omega)
  change heightRun _ (schedule _ (.pushR::.pushR::(List.replicate (n+1) .pushL++[.popR,.popR])))=_
  simp only [schedule,heightRun,heightStep,schedule_append,stamp]
  rw [(run_append ..).1,push_run]
  have first : heightStep t .popR ((rise (a+1+1+1) (n+1)).reverse++((xs++[a+1])++[a+1+1])) =
      (List.replicate (n+1) t).reverse++xs++[g₁] := by
    simp only [heightStep,List.reverse_append,List.reverse_reverse,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append]
    change (scanFrom t g₂ ((g₁::xs.reverse)++rise (a+1+1+1) (n+1))).reverse=_
    rw [old,allstamped]; simp [List.append_assoc]
  have second : heightStep (t+1) .popR ((List.replicate (n+1) t).reverse++xs++[g₁]) =
      List.replicate n t++(t+1)::xs := by
    simp only [heightStep,List.reverse_append,List.reverse_reverse,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append]
    change (scanFrom (t+1) g₁ (xs.reverse++List.replicate (n+1) t)).reverse=_
    rw [allcold,List.replicate_succ,scanFrom,ite_eq_left xlo,tied]
    simp [List.append_assoc]
  simp only [heightRun,show t-1+1=t by omega]
  rw [first,second]
  simp [t]; omega

private theorem pushL_stack (n l r : Nat) :
    StackRun (l,r) (List.replicate n .pushL) (l+n,r) := by
  induction n generalizing l with
  | zero => simp; exact .nil _
  | succ n ih =>
    rw [List.replicate_succ]
    exact .cons (.pushL ..) (by simpa [Nat.add_assoc,Nat.add_comm 1 n] using ih (l+1))

theorem proxyBirth_legal (xs : List Int) (a : Int) (n : Nat) :
    Legal xs (schedule a (proxyBirth n)) := by
  let l := xs.length
  have main := pushL_stack (n+1) l 2
  have pops : StackRun (l+(n+1),2) [.popR,.popR] (l+(n+1),0) :=
    .cons (.popR _ 1) (.cons (.popR _ 0) (.nil _))
  have whole : StackRun (l,0) (proxyBirth n) (l+(n+1),0) :=
    .cons (.pushR _ 0) (.cons (.pushR _ 1) (main.append pops))
  exact (stacked_size whole _ (schedule_ops ..) _ (by simp [l])).1

theorem proxyBirth_paid (xs : List Int) (a : Int) (n : Nat) :
    1≤heightRunCost xs (schedule a (proxyBirth n)) := by
  change 1≤1+_
  omega

end DequeLooks
