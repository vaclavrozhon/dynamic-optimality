import SplayTraversal.GapBlockArithmetic

/-! Binary words encode the colors of actual Splay frames. Disjoint pairs
are formed from the head (the deepest end of the original search path). -/
namespace SplayTraversal.Physical.Gap.BlockWords
open Block

def retained : List Bool → Nat
  | [] => 0
  | [a] => if a then 1 else 0
  | a::b::w => (if a || b then 1 else 0) + retained w

def fees : List Bool → Nat
  | [] | [_] => 0
  | a::b::w => (if a==b then 0 else 1) + fees w

private theorem pattern_even (F : List Bool → Nat) (g : Bool → Bool → Nat) (base : F [] = 0)
    (step : ∀a b w,F (a::b::w)=g a b+F w) (w endWord : List Bool) (even : w.length%2=0) :
    F (w++endWord) = F w + F endWord := by
  match w with
  | [] => simp [base]
  | [_] => simp at even
  | a::b::tail =>
    have h := pattern_even F g base step tail endWord (by simp at even; omega)
    simp only [List.cons_append,step,h,Nat.add_assoc]
termination_by w.length

theorem retained_append_pair (w : List Bool) (a b : Bool) (even : w.length%2=0) :
    retained (w++[a,b])=retained w+(if a||b then 1 else 0) := by
  simpa only [retained,Nat.add_zero,Nat.sub_zero] using pattern_even retained _ rfl
    (fun _ _ _=>rfl) w [a,b] even

theorem fees_append_pair (w : List Bool) (a b : Bool) (even : w.length%2=0) :
    fees (w++[a,b])=fees w+(if a==b then 0 else 1) := by
  simpa only [fees,Nat.add_zero,Nat.sub_zero] using pattern_even fees _ rfl
    (fun _ _ _=>rfl) w [a,b] even

theorem retained_append_single (w : List Bool) (a : Bool) (even : w.length%2=0) :
    retained (w++[a])=retained w+(if a then 1 else 0) := by
  simpa only [retained,Nat.sub_zero] using pattern_even retained _ rfl (fun _ _ _=>rfl) w [a] even

theorem fees_append_single (w : List Bool) (a : Bool) (even : w.length%2=0) :
    fees (w++[a])=fees w := by
  simpa only [fees,Nat.sub_zero,Nat.add_zero] using pattern_even fees _ rfl (fun _ _ _=>rfl) w [a] even

private def nz (k : Nat) (ms : List Nat) := if k=0 then ms else k::ms

/-- Leading true run (possibly zero), followed by all positive later runs. -/
def parts : List Bool → Nat × List Nat
  | [] => (0,[])
  | true::w => ((parts w).1+1,(parts w).2)
  | false::w => (0,nz (parts w).1 (parts w).2)

def runs (w : List Bool) := nz (parts w).1 (parts w).2

@[simp] theorem runs_nil : runs []=[] := rfl
@[simp] theorem runs_false (w : List Bool) : runs (false::w)=runs w := by rfl
@[simp] theorem runs_true (w : List Bool) : runs (true::w)=((parts w).1+1)::(parts w).2 := by
  simp [runs,parts,nz]

theorem positive_runs (w : List Bool) : Positive (runs w) := by
  have tail : ∀u : List Bool, Positive (parts u).2 := by
    intro u
    induction u with
    | nil => simp [parts,Positive]
    | cons x u ih =>
      cases x with
      | true => exact ih
      | false =>
        simp only [parts,nz]
        split
        · exact ih
        · rename_i ne
          intro a am; rcases List.mem_cons.mp am with rfl|m
          · omega
          · exact ih _ m
  unfold runs nz
  split
  · exact tail w
  · rename_i ne
    intro a am;rcases List.mem_cons.mp am with rfl|m
    · omega
    · exact tail w _ m

private theorem full_count (w : List Bool) :
    (parts w).1+(parts w).2.sum=w.count true := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp only [parts,List.count_cons] <;>
      simp_all [nz] <;> (first | omega | split <;> simp_all <;> omega)

theorem runs_sum (w : List Bool) : (runs w).sum=w.count true := by
  have h:=full_count w
  unfold runs nz
  split <;> simp_all

private theorem parts_replicate (k : Nat) (w : List Bool) :
    parts (List.replicate k true++w)=((parts w).1+k,(parts w).2) := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ,parts,ih,Nat.add_assoc]

theorem runs_replicate (k : Nat) : runs (List.replicate k true)=nz k [] := by
  have h := parts_replicate k []
  simp only [List.append_nil,parts,Nat.zero_add] at h
  simp [runs,h]

theorem runs_separated (u v : List Bool) : runs (u++false::v)=runs u++runs v := by
  have aux : parts (u++false::v)=((parts u).1,(parts u).2++runs v) := by
    induction u with
    | nil => rfl
    | cons a u ih =>
      cases a <;> simp only [List.cons_append,parts,ih]
      simp [nz];split <;> simp [*]
  unfold runs at aux ⊢
  simp only [aux]
  unfold nz
  split <;> simp [*]

private theorem blocksInd {P : List Bool → Prop}
    (finish : ∀k,P (List.replicate k true))
    (grow : ∀k w,P w→P (List.replicate k true++false::w)) (w : List Bool) : P w := by
  have cut (u : List Bool) : (∃k,u=List.replicate k true) ∨
      ∃k v,u=List.replicate k true++false::v := by
    induction u with
    | nil => exact .inl ⟨0,rfl⟩
    | cons a u ih =>
      cases a with
      | false => exact .inr ⟨0,u,rfl⟩
      | true =>
        rcases ih with ⟨k,rfl⟩|⟨k,v,rfl⟩
        · exact .inl ⟨k+1,by simp [List.replicate_succ]⟩
        · exact .inr ⟨k+1,v,by simp [List.replicate_succ]⟩
  rcases cut w with ⟨k,rfl⟩|⟨k,v,rfl⟩
  · exact finish k
  · exact grow k v (blocksInd finish grow v)
termination_by w.length
decreasing_by subst_vars; simp_all; omega

theorem runs_reverse (w : List Bool) : runs w.reverse=(runs w).reverse := by
  induction w using blocksInd with
  | finish k => simp [runs_replicate,nz];split <;> simp [*]
  | grow k w ih =>
    simp only [List.reverse_append,List.reverse_cons,List.reverse_replicate,List.append_assoc,
      List.cons_append,List.nil_append,runs_separated,List.reverse_append,ih,runs_replicate]
    simp [nz];split <;> simp [*]

/-- Low first or last in a low run; a provided preceding true can
disqualify its first position but cannot disqualify a mixed-pair endpoint. -/
private def endpoints (previous : Bool) : List Bool → Nat
  | [] => 0
  | false::w => endpoints false w
  | true::w => (if previous && w.headD false then 0 else 1) + endpoints true w

private theorem fees_endpoints (w : List Bool) (previous : Bool) : fees w ≤ endpoints previous w := by
  match w with
  | [] => simp [fees,endpoints]
  | [_] => simp [fees]
  | a::b::v =>
    have tail := fees_endpoints v b
    cases a <;> cases b <;> simp [fees,endpoints,List.headD] at * <;> omega
termination_by w.length

private theorem endpoints_true_run (k : Nat) (v : List Bool)
    (sep : v.headD false=false) : endpoints true (List.replicate (k+1) true++v)=1+endpoints true v := by
  induction k with
  | zero => change (if true && v.headD false then 0 else 1) + _ = _; rw [sep]; rfl
  | succ k ih => simpa only [List.replicate_succ,List.cons_append,endpoints,List.headD_cons,
      Bool.and_self,ite_true,Nat.zero_add] using ih

private theorem endpoints_run (k : Nat) (v : List Bool) (sep : v.headD false=false) :
    endpoints false (List.replicate k true++v)=
      (if k=0 then 0 else slots k)+endpoints true v := by
  cases k with
  | zero =>
    cases v with
    | nil => rfl
    | cons a v => cases a <;> simp_all [endpoints]
  | succ k =>
    cases k with
    | zero => simp [slots,endpoints]
    | succ k =>
      rw [List.replicate_succ,List.cons_append,endpoints,endpoints_true_run k v sep]
      simp [slots];omega

private theorem endpoint_capacity (w : List Bool) : endpoints false w=capacity (runs w) := by
  induction w using blocksInd with
  | finish k =>
    have e := endpoints_run k [] rfl
    by_cases zero : k=0 <;> simpa [endpoints,runs_replicate,nz,capacity,zero] using e
  | grow k w ih =>
    have e := endpoints_run k (false::w) rfl
    simp only [endpoints,ih] at e
    rw [e,runs_separated,runs_replicate]
    simp [nz,capacity];split <;> simp [*]

theorem fees_le_capacity (w : List Bool) : fees w ≤ capacity (runs w) :=
  (fees_endpoints w false).trans_eq (endpoint_capacity w)

theorem fees_special (w : List Bool) : fees w+1 ≤ capacity (runs (true::w)) := by
  rw [←endpoint_capacity]
  simp [endpoints]
  have := fees_endpoints w true
  omega

theorem retained_le_count (w : List Bool) : retained w≤w.count true := by
  match w with
  | [] => decide
  | [a] => cases a <;> decide
  | a::b::w =>
    have ih:=retained_le_count w
    cases a <;> cases b <;> simp [retained] at * <;> omega
termination_by w.length

private theorem retained_run (k : Nat) (u : List Bool) :
    retained (List.replicate k true++u)≤(k+1)/2+u.count true := by
  match k with
  | 0 => simpa using retained_le_count u
  | 1 => cases u with
    | nil => decide
    | cons a v =>
      have h:=retained_le_count v
      cases a <;> simp [retained] at * <;> omega
  | k+2 =>
    have h:=retained_run k u
    simp only [List.replicate_succ,List.cons_append,retained,Bool.or_self,ite_true]
    omega

theorem retained_special (w : List Bool) :
    retained w ≤ (parts w).2.sum + ((parts w).1+1)/2 := by
  induction w using blocksInd with
  | finish k =>
    have h:=retained_run k []
    have eq:=parts_replicate k []
    simp only [List.append_nil,parts,Nat.zero_add] at eq
    simpa [eq] using h
  | grow k w ih =>
    have h:=retained_run k (false::w)
    have eq:=parts_replicate k (false::w)
    simp only [parts,Nat.zero_add] at eq
    rw [eq]
    change _≤(runs w).sum+(k+1)/2
    rw [runs_sum]
    simpa [List.count_cons,Nat.add_comm] using h

/-- Product of twice the lengths of all maximal true (low) runs. -/
def potential (w : List Bool) := weight (runs w)

@[simp] theorem potential_nil : potential []=1 := rfl
@[simp] theorem potential_false (w : List Bool) : potential (false::w)=potential w := rfl
theorem potential_pos (w : List Bool) : 0<potential w := positive_weight _ (positive_runs w)
theorem potential_reverse (w : List Bool) : potential w.reverse=potential w := by
  simp [potential,runs_reverse,weight]

theorem potential_separated (u v : List Bool) :
    potential (u++false::v)=potential u*potential v := by
  simp [potential,runs_separated,weight]

private theorem weight_nz (k : Nat) (ms : List Nat) :
    weight (nz k ms)=max 1 (2*k)*weight ms := by
  by_cases z:k=0
  · simp [nz,z]
  · simp [nz,z,max_eq_right (by omega:1≤2*k)]

theorem potential_high_prefix (k : Nat) (s : List Bool) :
    potential (List.replicate k false++s)=potential s := by
  induction k with
  | zero => simp
  | succ k h => simpa only [List.replicate_succ,List.cons_append,potential_false] using h

private theorem max_double_add (a b : Nat) :
    max 1 (2*(a+b))≤max 1 (2*a)*max 1 (2*b) := by
  by_cases za:a=0
  · simp [za]
  by_cases zb:b=0
  · simp [zb]
  have ha := Nat.mul_le_mul_left a (by omega:1≤b)
  have hb := Nat.mul_le_mul_right b (by omega:1≤a)
  rw [max_eq_right (by omega:1≤2*(a+b)),max_eq_right (by omega:1≤2*a),max_eq_right (by omega:1≤2*b)]
  simp only [Nat.mul_one,Nat.one_mul] at ha hb
  nlinarith only [ha,hb]

theorem potential_low_prefix (k : Nat) (s : List Bool) :
    potential (List.replicate k true++s)≤max 1 (2*k)*potential s := by
  simp only [potential,runs,parts_replicate,weight_nz]
  calc
    _ ≤ (max 1 (2*(parts s).1)*max 1 (2*k))*weight (parts s).2 :=
      Nat.mul_le_mul_right _ (max_double_add _ _)
    _ = _ := by ac_rfl

theorem potential_one_block (L H : Nat) :
    potential (List.replicate L true++List.replicate H false)=max 1 (2*L) := by
  cases H with
  | zero => simp [potential,runs_replicate,weight_nz]
  | succ H =>
    rw [List.replicate_succ,potential_separated]
    have e:=potential_high_prefix H []
    simp only [List.append_nil,potential_nil] at e
    rw [e,Nat.mul_one]
    simp [potential,runs_replicate,weight_nz]

theorem ordinary_step (w s : List Bool) (old new : Nat) :
    let before:=potential (w.reverse++false::(List.replicate old false++s))
    let after:=potential (List.replicate (retained w) true++(List.replicate new false++s))
    after≤before ∧ 2^(fees w)+2*after≤16+2*before := by
  dsimp only
  rw [potential_separated,potential_high_prefix,potential_reverse]
  have merge:=potential_low_prefix (retained w) (List.replicate new false++s)
  rw [potential_high_prefix] at merge
  have hi:retained w≤(runs w).sum:=by rw [runs_sum]; exact retained_le_count w
  apply prefix_step (runs w) (positive_runs w) (fees_le_capacity w) (potential_pos s)
    (ordinary_prefix _ (positive_runs w) _ hi) _ merge
  intro ne
  cases e:runs w with
  | nil => contradiction
  | cons a as =>
    have pos := positive_runs w a (by simp [e])
    simp only [e,List.sum_cons] at hi ⊢
    omega

theorem special_step (w s : List Bool) :
    let before:=potential (w.reverse++true::false::s)
    let after:=potential (List.replicate (retained w) true++false::true::s)
    after≤before ∧ 2^(fees w+1)+2*after≤16+2*before := by
  dsimp only
  let m := (parts w).1+1
  let ms := (parts w).2
  let ow := ms++[m]
  have pr : Positive (m::ms) := by simpa [m,ms] using positive_runs (true::w)
  have tail : Positive ms := fun a h => pr a (.tail _ h)
  have op : Positive ow := by
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact tail _ h
    · have eq:x=m:=by simpa using h
      rw [eq]; exact Nat.zero_lt_succ _
  have oldeq : potential (w.reverse++true::false::s)=weight ow*potential s := by
    have eq : (true::w).reverse=w.reverse++[true] := by simp
    rw [show w.reverse++true::false::s=(w.reverse++[true])++false::s by simp,
      potential_separated,←eq,potential_reverse]
    simp [potential,ow,weight,m,ms,Nat.mul_comm]
  rw [oldeq]
  have fee : fees w+1 ≤ capacity ow := by
    simpa [ow,ms,m,capacity,Nat.add_comm] using fees_special w
  have h := special_prefix ms tail (m:=m) (C:=retained w) (Nat.zero_lt_succ _) (retained_special w)
  have merge := potential_low_prefix (retained w) (false::true::s)
  rw [potential_false] at merge
  have small := potential_low_prefix 1 s
  change potential (true::s)≤2*potential s at small
  have final : potential (List.replicate (retained w) true++false::true::s)
        ≤ (2*max 1 (2*retained w))*potential s := by
    calc
      _ ≤ _ := merge
      _ ≤ max 1 (2*retained w)*(2*potential s) := Nat.mul_le_mul_left _ small
      _ = _ := by ac_rfl
  apply prefix_step ow op fee (potential_pos s) h _ final
  intro _
  have hi:=retained_special w
  change retained w ≤ ms.sum + m/2 at hi
  have mp:0<m:=Nat.zero_lt_succ _
  simp [ow]
  omega

end SplayTraversal.Physical.Gap.BlockWords
