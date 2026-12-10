import Mathlib.Tactic

/-! Arithmetic of the low runs on the physical path to a fixed lower wall. -/
namespace SplayTraversal.Physical.Gap.Block

def slots (m : Nat) : Nat := if m<2 then 1 else 2

def capacity (ms : List Nat) : Nat := (ms.map slots).sum

def weight (ms : List Nat) : Nat := (ms.map (2*·)).prod

def Positive (ms : List Nat) := ∀m∈ms,0<m

@[simp] theorem capacity_nil : capacity []=0 := rfl
@[simp] theorem capacity_cons (m : Nat) (ms : List Nat) :
    capacity (m::ms)=slots m+capacity ms := rfl
@[simp] theorem weight_nil : weight []=1 := rfl
@[simp] theorem weight_cons (m : Nat) (ms : List Nat) :
    weight (m::ms)=(2*m)*weight ms := rfl

theorem capacity_eq (ms : List Nat) :
    capacity ms=ms.length+(ms.filter (fun m=>decide (2≤m))).length := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    by_cases h:m<2
    · simp [ih,slots,h,show ¬2≤m by omega];omega
    · simp [ih,slots,h,show 2≤m by omega];omega

private theorem split_pos {m : Nat} {ms : List Nat} (h : Positive (m::ms)) :
    0<m ∧ Positive ms :=
  ⟨h m (.head _),fun x hx=>h x (.tail _ hx)⟩

private theorem points (m : Nat) (pos : 0<m) :
    2^(slots m) ≤ 2*m ∧ 2^(slots m)*m ≤ slots m*(2*m) := by
  by_cases h:m<2
  · have one:m=1:=by omega
    subst m;decide
  · simp [slots,h];omega

/-- Every disjoint mixed pair consumes an endpoint slot. A singleton run has
one possible endpoint, and every longer run has two. -/
theorem capacity_weight (ms : List Nat) (pos : Positive ms) :
    2^(capacity ms)≤weight ms := by
  induction ms with
  | nil => decide
  | cons m ms ih =>
    obtain ⟨p,rest⟩:=split_pos pos
    simpa only [capacity_cons,weight_cons,pow_add] using
      Nat.mul_le_mul (points m p).1 (ih rest)

/-- The contribution of the longest run never loses a factor depending on
its length. Each run's contribution is bounded by its endpoint slots. -/
theorem capacity_sum (ms : List Nat) (pos : Positive ms) :
    2^(capacity ms)*ms.sum ≤ capacity ms*weight ms := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    obtain ⟨p,rest⟩:=split_pos pos
    have q:=points m p
    have first:=Nat.mul_le_mul q.2 (capacity_weight ms rest)
    have second:=Nat.mul_le_mul q.1 (ih rest)
    simp only [capacity_cons,weight_cons,List.sum_cons,pow_add]
    nlinarith only [first,second]

theorem positive_weight (ms : List Nat) (pos : Positive ms) : 0<weight ms :=
  (Nat.pow_pos (a:=2) (by decide)).trans_le (capacity_weight ms pos)

theorem double_sum (ms : List Nat) (pos : Positive ms) :
    2*ms.sum≤weight ms := by
  induction ms with
  | nil => decide
  | cons m ms ih =>
    obtain ⟨pm,rest⟩:=split_pos pos
    by_cases empty:ms=[]
    · simp [empty]
    · have len:0<ms.sum:=by
        cases ms with
        | nil => contradiction
        | cons r rs =>
          have rr:= (split_pos rest).1
          simp only [List.sum_cons];omega
      have sw:=ih rest
      have w2:2≤weight ms:=by omega
      have main:=Nat.mul_le_mul (show 1≤m by omega) (show 0≤weight ms-2 by omega)
      have aux:=Nat.sub_add_cancel w2
      simp only [weight_cons,List.sum_cons]
      nlinarith only [sw,main,aux,pm]

theorem ordinary_prefix (ms : List Nat) (pos : Positive ms)
    (C : Nat) (upper : C≤ms.sum) : max 1 (2*C)≤weight ms :=
  max_le (positive_weight ms pos) ((Nat.mul_le_mul_left 2 upper).trans (double_sum ms pos))

/-- The exceptional bottom rotation inserts a singleton below a high key.
All frames of the formerly last low run above this pair halve before its
boundary. -/
theorem special_prefix (ms : List Nat) (pos : Positive ms)
    {m C : Nat} (pm : 0<m) (upper : C≤ms.sum+m/2) :
    2*max 1 (2*C)≤weight (ms++[m]) := by
  have append : weight (ms++[m])=weight ms*(2*m) := by simp [weight]
  rw [append]
  by_cases empty:ms=[]
  · subst ms
    simp only [List.sum_nil,Nat.zero_add] at upper
    simp only [weight_nil,Nat.one_mul]
    omega
  · have s:0<ms.sum:=by
      cases ms with
      | nil=>contradiction
      | cons t ts => have h:=(split_pos pos).1;simp only [List.sum_cons];omega
    have sw:=double_sum ms pos
    have w2:2≤weight ms:=by omega
    have aux:=Nat.mul_le_mul (show 0≤weight ms-2 by omega) (show 0≤m-1 by omega)
    have a:=Nat.sub_add_cancel w2
    have b:=Nat.sub_add_cancel (show 1≤m by omega)
    have cross:2*(m-1)≤weight ms*(m-1):=Nat.mul_le_mul_right _ w2
    have tmp:2*C≤2*ms.sum+2*(m-1):=by omega
    have posprod:=Nat.mul_le_mul (show 1≤weight ms by omega) (show 2≤2*m by omega)
    by_cases one:2*C≤1
    · rw [max_eq_left one];omega
    · rw [max_eq_right (by omega)]
      nlinarith only [sw,cross,b,tmp]

/-- A pointwise statement suitable for the original physical state before
and after one true search. Suffix products can be included on both sides
of the prefix bound, because all omitted factors are positive. -/
theorem moment_step {M a old new : Nat} (slots_bound : M≤a)
    (available : 2^a≤old) (monotone : new≤old)
    (consumed : 2^a*new≤4*a*old) :
    2^M ≤ 16+2*(old-new) := by
  have mono:=Nat.pow_le_pow_right (by decide : 0<2) slots_bound
  by_cases small:a≤4
  · have le:=Nat.pow_le_pow_right (by decide : 0<2) small
    exact mono.trans (le.trans (by omega))
  by_cases five:a=5
  · subst a;norm_num at available consumed mono;omega
  have grow (k : Nat) (hk:6≤k) : 8*k≤2^k := by
    induction k,hk using Nat.le_induction with
    | base => decide
    | succ t ht ih => rw [pow_succ];omega
  have big:=grow a (by omega)
  have scaled:=Nat.mul_le_mul_right old big
  have zero:0<2^a:=Nat.pow_pos (by decide)
  have half:2*new ≤ old:=by
    have bd:2^a*(2*new)≤2^a*old:=by nlinarith only [consumed,scaled]
    exact Nat.le_of_mul_le_mul_left bd zero
  omega

theorem prefix_step (ms : List Nat) (pos : Positive ms) {M head tail post : Nat}
    (cost : M≤capacity ms) (live : 0<tail) (head_le : head≤weight ms)
    (head_sum : ms≠[] → head≤4*ms.sum) (merge : post≤head*tail) :
    post≤weight ms*tail ∧ 2^M+2*post≤16+2*(weight ms*tail) := by
  have down:=merge.trans (Nat.mul_le_mul_right _ head_le)
  refine ⟨down,?_⟩
  by_cases empty:ms=[]
  · subst ms
    have zero:M=0:=by simpa using cost
    rw [zero,pow_zero];omega
  · have old:=capacity_weight ms pos
    have total:2^(capacity ms)≤weight ms*tail:=
      old.trans (by simpa using Nat.mul_le_mul_left (weight ms) (show 1≤tail from live))
    have h:=head_sum empty
    have bound:=capacity_sum ms pos
    have thin:2^(capacity ms)*head≤4*capacity ms*weight ms:=by
      have tmp:=Nat.mul_le_mul_left (2^(capacity ms)) h
      nlinarith only [tmp,bound]
    have ratio:2^(capacity ms)*post≤4*capacity ms*(weight ms*tail):=calc
      _≤2^(capacity ms)*(head*tail):=Nat.mul_le_mul_left _ merge
      _=(2^(capacity ms)*head)*tail:=by ring
      _≤(4*capacity ms*weight ms)*tail:=Nat.mul_le_mul_right _ thin
      _=_:=by ring
    have raw:=moment_step cost total down ratio
    omega

/-- Sum true row prices and pay only new stock on dates where the wall
changes. Ending stock is left available for a later interval. -/
theorem full_epoch {n : Nat} (M after startup : Fin n→Nat) (V : Fin (n+1)→Nat)
    (row : ∀i,2^(M i)+2*after i≤16+2*V i.castSucc)
    (handoff : ∀i,V i.succ ≤ after i+startup i) :
    (∑i,2^(M i))+2*V (Fin.last n) ≤ 16*n+2*V 0+2*(∑i,startup i) := by
  classical
  let W (i : Fin (n+1)):=2*V i
  have local' (i : Fin n) : 2^(M i)+W i.succ ≤ (16+W i.castSucc)+2*startup i := by
    have one:=row i
    have next:=handoff i
    dsimp [W];omega
  have raw:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>local' i)
  have tax : (∑i,2*startup i)=2*(∑i,startup i) := (Finset.mul_sum ..).symm
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,tax] at raw
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at raw
  have tel:=(Fin.sum_univ_castSucc W).symm.trans (Fin.sum_univ_succ W)
  change (∑i,2^(M i))+W (Fin.last n) ≤ 16*n+W 0+2*(∑i,startup i)
  omega

end SplayTraversal.Physical.Gap.Block
#print axioms SplayTraversal.Physical.Gap.Block.moment_step
