import Audits.PhysicalBin
import Audits.GridTelescope

/-! Any list of distinct sponsored physical cells, with a non-growing level
and a delivered date in the sponsor's lifetime, is uniformly sparse. The
calendar need not arise from a particular square or rectangular row table. -/

namespace DequeCalendarPayments
open DequeCalendar DequeOscillator DequePhysicalBin DequeGrid DequeGrid.Grid
open DequeTransport.Trace

structure Sheet (n : Nat) where
  cal : Calendar
  sealing : Sealing cal
  dates : Nat→List Nat
  parent : Nat→Nat
  sampled : List (Nat×Nat)
  distinct : sampled.Nodup
  sample_info : ∀p z,(p,z)∈sampled → p<n ∧ z<n ∧
    logHeight (fun x=>(dates x).length) z≤logHeight (fun x=>(dates x).length) p
  farKnown : ∀x<n,∀t,cal.far x t→t∈dates x
  siblings : ∀p<n,∀q<n,∀t,parent p=parent q→cal.birth p<t→t<cal.death p→
    cal.birth q<t→t<cal.death q→p=q
  delivered : ∀p z,(p,z)∈sampled→∃v : Entry cal,
    v.row=parent p ∧ v.key=z ∧ cal.birth p<v.date ∧ v.date<cal.death p

private def total (xs : List α) (f : α→Nat) := (xs.map f).sum

private theorem eq_sum (xs : List α) (f g : α→Nat) (eq : ∀a∈xs,f a=g a) :
    total xs f=total xs g := by simp [total,List.map_congr_left eq]

private theorem le_sum (xs : List α) (f g : α→Nat) (h : ∀x∈xs,f x≤g x) :
    total xs f≤total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h _ List.mem_cons_self) (ih (fun a ha=>h a (List.mem_cons_of_mem _ ha)))

private theorem add_sum (xs : List α) (f g : α→Nat) :
    total xs (fun x=>f x+g x)=total xs f+total xs g := by induction xs <;> simp_all [total] <;> omega

private theorem const_sum (xs : List α) (a : Nat) :
    total xs (fun _=>a)=a*xs.length := by induction xs <;> simp_all [total,Nat.mul_succ] <;> omega

private theorem scale_sum (xs : List α) (a : Nat) (f : α→Nat) :
    total xs (fun x=>a*f x)=a*total xs f := by induction xs <;> simp_all [total,Nat.mul_add]

private theorem swap (xs : List α) (ys : List β) (f : α→β→Nat) :
    total xs (fun x=>total ys (f x))=total ys (fun y=>total xs (fun x=>f x y)) := by
  induction xs with
  | nil => simpa [total] using (const_sum ys 0).symm
  | cons x xs ih =>
    change total ys (f x)+total xs (fun x=>total ys (f x))=total ys (fun y=>f x y+total xs (fun x=>f x y))
    rw [ih,add_sum]

private theorem one (xs : List Nat) (nd : xs.Nodup) (v i : Nat) :
    total xs (fun u=>if i=u then v else 0)=if i∈xs then v else 0 := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    change (if i=x then v else 0)+total xs (fun u=>if i=u then v else 0)=_
    rw [ih tail]; by_cases eq : i=x <;> simp_all

private theorem count (xs : List α) (p : α→Bool) :
    (xs.filter p).length=total xs (fun x=>if p x then 1 else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases v : p x <;> simp [total,List.filter,v] at * <;> omega

private theorem filter_sum (xs : List α) (p : α→Bool) (f : α→Nat) :
    total (xs.filter p) f=total xs (fun x=>if p x then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases v : p x <;> simp [total,List.filter,v] at * <;> omega

private theorem any_sum (xs : List Nat) (f : Nat→Nat) {a : Nat} (mem : a∈xs) : f a≤total xs f := by
  induction xs with
  | nil => contradiction
  | cons u xs ih =>
    change f a≤f u+total xs f
    rcases List.mem_cons.mp mem with eq | h
    · subst a; omega
    · have := ih h; omega

private theorem bin_in_height (n : Nat) : activityBin n≤(1+n).log2+1 := by
  apply activityBin_le_of_le_pow
  have floor := Nat.lt_log2_self (n:=1+n)
  omega

namespace Sheet

def activity {n : Nat} (s : Sheet n) (x : Nat) := (s.dates x).length

private noncomputable def date {n : Nat} (s : Sheet n) (a : Nat×Nat) : Nat := by
  classical
  exact if h : a∈s.sampled then
    (Classical.choose (s.delivered _ _ h)).date else 0

private noncomputable def point {n : Nat} (s : Sheet n) (a : Nat×Nat) : Cell :=
  ⟨s.parent a.1,s.cal.death a.2,s.date a⟩

private theorem point_cert {n : Nat} (s : Sheet n) {a : Nat×Nat} (ha : a∈s.sampled) :
    ∃v : Entry s.cal, v.row=s.parent a.1 ∧ v.key=a.2 ∧ v.date=s.date a ∧
      s.cal.birth a.1<v.date ∧ v.date<s.cal.death a.1 := by
  classical
  obtain ⟨p,z⟩ := a
  have arg := s.delivered _ _ ha
  obtain ⟨vr,vk,openI,closeI⟩ := Classical.choose_spec arg
  exact ⟨Classical.choose arg,vr,vk,by simp [date,ha],openI,closeI⟩

private theorem site_injective {n : Nat} (s : Sheet n) {a b : Nat×Nat} (aa : a∈s.sampled) (bb : b∈s.sampled)
    (same : ((s.point a).row,(s.point a).key)=((s.point b).row,(s.point b).key)) : a=b := by
  obtain ⟨u,x⟩ := a; obtain ⟨v,y⟩ := b
  have common := congrArg Prod.fst same
  have names := congrArg Prod.snd same
  change s.parent u=s.parent v at common
  change s.cal.death x=s.cal.death y at names
  have xy := s.cal.deathUnique names
  subst y
  obtain ⟨a,ar,ak,_,ab,ad⟩ := s.point_cert aa
  obtain ⟨b,br,bk,_,bbirth,bd⟩ := s.point_cert bb
  have rows : a.row=b.row := by simpa only [ar,br] using common
  have ids : a.key=b.key := ak.trans bk.symm
  have hi := a.latest (ids ▸ b.farMark) (by rw [rows]; exact b.dateBefore)
  have lo := b.latest (ids ▸ a.farMark) (by rw [←rows]; exact a.dateBefore)
  change s.cal.birth v<b.date at bbirth
  change b.date<s.cal.death v at bd
  have eq := s.siblings u (s.sample_info _ _ aa).1 v (s.sample_info _ _ bb).1 a.date common ab ad (by omega) (by omega)
  simp [eq]

private def bin {n : Nat} (s : Sheet n) (j : Nat) :=
  s.sampled.filter (fun e=>decide (activityBin (s.activity e.2)=j))

private def targets {n : Nat} (s : Sheet n) (j : Nat) :=
  (List.range n).filter (fun z=>decide (0<s.activity z ∧ activityBin (s.activity z)=j))

private def sponsors {n : Nat} (s : Sheet n) (j : Nat) :=
  (List.range n).filter (fun p=>decide (j≤logHeight s.activity p+1))

private theorem positive {n : Nat} (s : Sheet n) {p z : Nat} (hard : (p,z)∈s.sampled) : 0<s.activity z := by
  obtain ⟨g,_,key,_,_,_⟩ := s.point_cert hard
  have zsize := (s.sample_info _ _ hard).2.1
  exact List.length_pos_of_mem (s.farKnown z zsize _ (key ▸ g.farMark))

private noncomputable def input {n : Nat} (s : Sheet n) (j : Nat) : Input s.cal j where
  keys := s.targets j
  dates := s.dates
  rows := (s.sponsors j).map s.parent
  marks := sorted ((s.bin j).map s.point)
  ordered := by
    apply sorted_before
    apply List.pairwise_map.mpr; apply List.pairwise_map.mpr
    have nd : (s.bin j).Nodup := List.filter_sublist.nodup s.distinct
    exact nd.imp_of_mem (fun ha hb ne eq=>ne (s.site_injective (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1 eq))
  rowKnown := by
    intro e he
    obtain ⟨⟨p,z⟩,hz,rfl⟩ := List.mem_map.mp (sorted_mem.mp he)
    obtain ⟨active,test⟩ := List.mem_filter.mp hz
    have cls := of_decide_eq_true test
    obtain ⟨pn,_,heights⟩ := s.sample_info _ _ active
    apply List.mem_map.mpr; refine ⟨p,List.mem_filter.mpr ⟨List.mem_range.mpr pn,?_⟩,rfl⟩
    have dyad := bin_in_height (s.activity z)
    change activityBin (s.activity z)=j at cls
    change (1+s.activity z).log2≤(1+s.activity p).log2 at heights
    apply decide_eq_true
    change j≤(1+s.activity p).log2+1; omega
  classTest := fun _ hx=>of_decide_eq_true (List.mem_filter.mp hx).2
  farKnown := fun x hx=>s.farKnown x (List.mem_range.mp (List.mem_filter.mp hx).1)
  cert := by
    intro e he
    obtain ⟨⟨p,z⟩,hz,rfl⟩ := List.mem_map.mp (sorted_mem.mp he)
    obtain ⟨active,test⟩ := List.mem_filter.mp hz
    obtain ⟨v,row,ident,stamp,_,_⟩ := s.point_cert active
    have bound := (s.sample_info _ _ active).2.1
    refine ⟨v,row,stamp,congrArg s.cal.death ident,?_⟩
    rw [ident]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr bound,decide_eq_true ⟨s.positive active,of_decide_eq_true test⟩⟩

def price : Nat := 3+9*(4*16384*(1+(2*16384+1)*16))

private theorem paid {n : Nat} (s : Sheet n) (j : Nat) :
    (s.bin j).length≤2*(s.sponsors j).length+price*total (s.targets j) s.activity := by
  have physical := (s.input j).single_bin s.sealing
  rw [far_length] at physical
  change (s.bin j).length≤2*(s.sponsors j).length+price*((s.targets j).map (fun x=>(s.dates x).length)).sum
  simpa [input,sorted,price] using physical

private theorem row_fees {n : Nat} (s : Sheet n) (cap : Nat) :
    total (List.range cap) (fun j=>(s.sponsors j).length)≤total (List.range n) (logHeight s.activity)+2*n := by
  have per (h : Nat) :
      total (List.range cap) (fun j=>if j≤h+1 then 1 else 0)≤h+2 := by
    have eq := count (List.range cap) (fun j=>decide (j≤h+1))
    simp only [decide_eq_true_eq] at eq
    rw [←eq]
    have sub : (List.range cap).filter (fun j=>decide (j≤h+1)) ⊆ List.range (h+2) := by
      intro x hx; have a := of_decide_eq_true (List.mem_filter.mp hx).2
      exact List.mem_range.mpr (by omega)
    simpa using (List.filter_sublist.nodup List.nodup_range).length_le_of_subset sub
  unfold sponsors
  rw [eq_sum _ _ _ (fun j _=>count (List.range n) (fun x=>decide (j≤logHeight s.activity x+1))),swap]
  simp only [decide_eq_true_eq]
  calc _≤total (List.range n) (fun p=>logHeight s.activity p+2) := le_sum _ _ _ (fun p _=>per _)
       _=_ := by rw [add_sum,const_sum,List.length_range]

private theorem far_fees {n : Nat} (s : Sheet n) (cap : Nat) :
    total (List.range cap) (fun j=>total (s.targets j) s.activity)≤total (List.range n) s.activity := by
  unfold targets
  rw [eq_sum _ _ _ (fun j _=>filter_sum (List.range n) (fun x=>decide (0<s.activity x ∧ activityBin (s.activity x)=j)) s.activity),swap]
  apply le_sum; intro x _
  by_cases pos : 0<s.activity x
  · simp only [pos,true_and,decide_eq_true_eq]
    rw [one (List.range cap) List.nodup_range]; split <;> omega
  · simp [pos,const_sum]

private theorem all_bins {n : Nat} (s : Sheet n) (cap : Nat)
    (coverage : ∀a∈s.sampled,activityBin (s.activity a.2)<cap) :
    s.sampled.length=total (List.range cap) (fun j=>(s.bin j).length) := by
  unfold bin
  rw [eq_sum _ _ _ (fun j _=>count s.sampled (fun e=>decide (activityBin (s.activity e.2)=j))),swap]
  calc s.sampled.length=total s.sampled (fun _=>1) := by simp [const_sum]
       _=_ := eq_sum _ _ _ (by
         intro e he; simp only [decide_eq_true_eq,one, List.nodup_range,List.mem_range,coverage e he,ite_true])

/-- Count all sponsored cells of the list, including repeated target keys
on distinct physical rows. -/
theorem budget {n : Nat} (s : Sheet n) :
    s.sampled.length≤4*n+(2+price)*((List.range n).map s.activity).sum := by
  let cap := total (List.range n) s.activity+2
  have rank (p : Nat) : logHeight s.activity p≤s.activity p := by
    have pow (n : Nat) : n<2^n := by
      induction n with | zero => decide | succ x ih => rw [Nat.pow_succ]; omega
    have le := Nat.log2_self_le (by omega : 1+s.activity p≠0)
    change 2^(logHeight s.activity p)≤1+s.activity p at le
    have := pow (logHeight s.activity p); omega
  have classes := s.all_bins cap (by
    intro e he
    have zn := (s.sample_info _ _ he).2.1
    have sz := any_sum (List.range n) s.activity (List.mem_range.mpr zn)
    have maxj := bin_in_height (s.activity e.2)
    change activityBin (s.activity e.2)≤logHeight s.activity e.2+1 at maxj
    have r := rank e.2
    change s.activity e.2≤total (List.range n) s.activity at sz
    dsimp [cap]; omega)
  have main := le_sum (List.range cap) _ _ (fun j _=>s.paid j)
  rw [add_sum,scale_sum,scale_sum] at main
  have row := s.row_fees cap
  have far := s.far_fees cap
  have high : total (List.range n) (logHeight s.activity)≤total (List.range n) s.activity :=
    le_sum (List.range n) _ _ (fun p _=>rank p)
  have fees := Nat.add_le_add (Nat.mul_le_mul_left 2 row) (Nat.mul_le_mul_left price far)
  change s.sampled.length ≤ 4*n+(2+price)*total (List.range n) s.activity
  rw [Nat.add_mul]; omega

end Sheet
end DequeCalendarPayments
