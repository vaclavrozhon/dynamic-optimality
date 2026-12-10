import SplayLaminar.HarmonicDyads

/-! Boolean price of one entire physical FAR tape from dyadically
weighted real losses and true single frames. -/
namespace SplayLaminar.Arm.Capped
open SplayTraversal.Fringe DequeSplay DequeSplay.RightCompiler Finset
noncomputable section
attribute [local instance] Classical.propDecidable

def payments (f : Nat→Nat) (K:Nat) (m:Matching) :=
  (thinList f K (farSet m.before) (lost m)).length+
    (thinList f K (farSet m.before) (singleKeys m)).length

theorem harmonic_price (f:Nat→Nat) (mono : Monotone f) (m:Matching) (ord:m.before.Ordered) (h:Nat) :
    2^h*(colors f (contacts m)).card ≤ 4*(2^h*(if contacts m=[] then 0 else 1))+
      2*(contacts m).length+12*∑d∈range (h+1),dyadic h d*payments f (2^d) m := by
  let S:=farSet m.before
  let xs:=contacts m
  let C:=paidColors f m
  let X:=xs.toFinset
  let M:=fun c=>(fiber f c S).card
  let freq_:=fun c=>freq f c (lost m)+freq f c (singleKeys m)
  have whole:=(spine_order m.before ord).2
  rw [contour_before] at whole
  have pre:=List.pairwise_append.1 whole
  have nd:xs.Nodup:=pre.1.imp Nat.ne_of_lt
  have sorted:=pre.1.imp (fun h=>mono h.le)
  have sx:X⊆S:=by
    intro x xm
    apply List.mem_toFinset.2
    rw [contour_before]
    exact List.mem_append_left _ (List.mem_toFinset.1 xm)
  have directed {a b} (am:a∈X) (bm:b∈S\X) : f a≤f b := by
    obtain ⟨inS,out⟩:=mem_sdiff.1 bm
    have before:=List.mem_toFinset.1 inS
    rw [contour_before] at before
    rcases List.mem_append.1 before with off|rest
    · exact False.elim (out (List.mem_toFinset.2 off))
    · exact mono (pre.2.2 _ (List.mem_toFinset.1 am) _ rest).le
  have paidSeen : C⊆colors f xs := by
    intro c cm
    obtain ⟨x,xm,eq⟩:=mem_image.1 cm
    rcases List.mem_append.1 (List.mem_toFinset.1 xm) with l|s
    · exact mem_image.2 ⟨x,List.mem_toFinset.2 ((loss_partition m).mem_iff.1 (List.mem_append_left _ l)),eq⟩
    · exact mem_image.2 ⟨x,List.mem_toFinset.2 ((single_sublist m).subset s),eq⟩
  let missing:=C.filter (fun c=>∃z∈S\X,f z=c)
  have partial_ : missing.card ≤ (if xs=[] then 0 else 1) := by
    split
    next empty =>
      have no : colors f xs=∅ := by simp [colors,empty]
      apply le_of_eq
      exact card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2 fun c cm=>by
        have bad:=paidSeen (mem_filter.1 cm).1
        rw [no] at bad;exact Finset.notMem_empty _ bad)
    next _ =>
      apply card_le_one.2
      intro c cm d dm
      obtain ⟨paidC,y,ym,fy⟩:=mem_filter.1 cm
      obtain ⟨paidD,z,zm,fz⟩:=mem_filter.1 dm
      obtain ⟨v,vm,fv⟩:=mem_image.1 (paidSeen paidC)
      obtain ⟨w,wm,fw⟩:=mem_image.1 (paidSeen paidD)
      have left:=directed vm zm
      have right:=directed wm ym
      omega
  let G:=C.filter (fun c=>c∉missing ∧ M c≤2^h)
  have split_ : C⊆(G∪missing)∪heavy f (2^h) S X := by
    intro c cm
    by_cases bad:c∈missing
    · exact mem_union_left _ (mem_union_right _ bad)
    by_cases ok:M c≤2^h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨cm,bad,ok⟩))
    · exact mem_union_right _ (mem_filter.2 ⟨paidSeen cm,Nat.lt_of_not_ge ok⟩)
  have paidCost (c) (good:c∈G) :
      2^h ≤ 6*∑d∈range (h+1),dyadic h d*(if M c≤2^d then freq_ c else 0) := by
    obtain ⟨paid,full,small⟩:=mem_filter.1 good
    have exactFiber:fiber f c S=(xs.filter (fun y=>decide (f y=c))).toFinset := by
      ext y
      rw [mem_fiber,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
      constructor
      · rintro ⟨old,fc⟩
        refine ⟨?_,fc⟩
        by_contra unseen
        exact full (mem_filter.2 ⟨paid,y,mem_sdiff.2 ⟨old,fun yes=>unseen (List.mem_toFinset.1 yes)⟩,fc⟩)
      · rintro ⟨seen,fc⟩
        exact ⟨sx (List.mem_toFinset.2 seen),fc⟩
    have size:M c=freq f c xs := by
      change (fiber f c S).card=_
      rw [exactFiber,List.toFinset_card_of_nodup (nd.filter _)]
      rfl
    obtain ⟨x,xm,fx⟩:=mem_image.1 (paidSeen paid)
    have pos : 0<M c := card_pos.2 ⟨x,mem_fiber.2 ⟨sx xm,fx⟩⟩
    have bill:=paid_frequency f m sorted paid
    rw [←size] at bill
    exact dyadic_price _ _ _ small pos bill
  have subCount (d:Nat) :
      (∑c∈G,if M c≤2^d then freq_ c else 0)≤payments f (2^d) m := by
    let k:=light f (2^d) S
    have a:=fee_freqs f G k (lost m)
    have b:=fee_freqs f G k (singleKeys m)
    have splitFee (c:Nat) : (if M c≤2^d then freq_ c else 0) =
      (if k c then freq f c (lost m) else 0)+(if k c then freq f c (singleKeys m) else 0) := by
      by_cases tag:M c≤2^d <;> simp_all only [k,light,freq_,M,decide_eq_true_eq,ite_eq_left,ite_eq_right,ite_false,ite_true,zero_add]
    rw [sum_congr rfl (fun c _=>splitFee c),sum_add_distrib]
    exact Nat.add_le_add a b
  have bins:=sum_le_sum (s:=range (h+1)) (fun d _=>Nat.mul_le_mul_left (dyadic h d) (subCount d))
  simp_rw [mul_sum] at bins
  rw [sum_comm] at bins
  have all_:=sum_le_sum (s:=G) paidCost
  simp only [sum_const,Nat.nsmul_eq_mul,←mul_sum] at all_
  have lightPay:2^h*G.card ≤6*∑d∈range (h+1),dyadic h d*payments f (2^d) m := by
    rw [Nat.mul_comm]
    exact all_.trans (Nat.mul_le_mul_left 6 bins)
  have many:=matching_heavy f mono (2^h) m ord
  change (2^h+1)*(heavy f (2^h) S X).card ≤ xs.length+(2^h+1)*(if xs=[] then 0 else 1) at many
  have bigPay:2^h*(heavy f (2^h) S X).card≤xs.length+2^h*(if xs=[] then 0 else 1) := by
    by_cases ish:(heavy f (2^h) S X).card=0
    · simp [ish]
    rw [Nat.add_mul,Nat.add_mul] at many
    by_cases none_:xs=[] <;> simp only [none_,ite_eq_left,ite_eq_right,ite_false,ite_true,Nat.one_mul] at many ⊢ <;> omega
  have raw:=card_le_card split_
  have parts:=card_union_le (G∪missing) (heavy f (2^h) S X)
  have ls:=card_union_le G missing
  have paidCard:C.card≤G.card+missing.card+(heavy f (2^h) S X).card:=by omega
  have mulcard:=Nat.mul_le_mul_left (2^h) paidCard
  simp only [Nat.mul_add] at mulcard
  have exp:=Nat.mul_le_mul_left (2^h) partial_
  have budget:=Nat.mul_le_mul_left (2^h) (contacts_le_two_paid f m sorted)
  change 2^h*(colors f xs).card≤2^h*(2*C.card) at budget
  rw [Nat.mul_left_comm] at budget
  change 2^h*(colors f xs).card ≤ _
  nlinarith only [budget,lightPay,mulcard,bigPay,exp]

end
end SplayLaminar.Arm.Capped
#print axioms SplayLaminar.Arm.Capped.harmonic_price
