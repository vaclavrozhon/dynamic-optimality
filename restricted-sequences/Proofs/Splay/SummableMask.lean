import Splay.HoleDensity
import Splay.RelaxedInterval

/-! Physical root-window bounds from the two directional deficit scans. -/
namespace DequeSplay.Relaxed.SpineMatch
open Forest SplayHoleDensity
abbrev Slot := Nat × Option (Nat×Nat)

def slots : SpineMatch → List Slot
  | .done=>[]
  | .single a _ m=>(a,none)::m.slots
  | .pair a _ b _ m=>(a,none)::(b,some (a,b))::m.slots

theorem keys_slots (m : SpineMatch) : m.slots.map Prod.fst=m.before.roots := by
  induction m <;> simp_all [slots,before,roots]

theorem slot_holes (m : SpineMatch) :
    holes (m.slots.map Prod.snd)=m.singles+m.links.length := by
  induction m <;> simp_all [slots,singles,links,holes] <;> omega

theorem slot_pairs (m : SpineMatch) (P : Nat→Bool) :
    pairs ((m.slots.filter (fun s=>P s.1)).map Prod.snd)=m.links.filter (fun e=>P e.2) := by
  induction m with
  | done=>rfl
  | single a A m ih=>cases h:P a <;> simp [slots,links,pairs,h] at ih ⊢ <;> assumption
  | pair a A b B m ih=>
    cases h:P a <;> cases k:P b <;> simp [slots,links,pairs,h,k] at ih ⊢ <;> assumption

private theorem initial_filter {α : Type} (f : α→Bool) (L : List α)
    (front : L.Pairwise (fun a b=>f b=true → f a=true)) :
    ∃tail,L=L.filter f++tail := by
  induction L with
  | nil=>exact ⟨[],rfl⟩
  | cons x xs ih=>
    have pw:=List.pairwise_cons.mp front
    by_cases px : f x=true
    · obtain ⟨tail,eq⟩:=ih pw.2
      exact ⟨tail,by simpa [px] using congrArg (List.cons x) eq⟩
    · have no : xs.filter f=[]:=List.filter_eq_nil_iff.mpr (fun y m h=>px (pw.1 y m h))
      exact ⟨x::xs,by simp [px,no]⟩

private theorem interval_filter (P : Nat→Bool) (L : List Slot)
    (ord : L.Pairwise (fun a b=>a.1<b.1))
    (conv : Interval (fun a=>P a=true) (L.map Prod.fst)) :
    ∃pre post,L=pre++(L.filter (fun i=>P i.1))++post := by
  induction L with
  | nil=>exact ⟨[],[],rfl⟩
  | cons a xs ih=>
    have pw:=List.pairwise_cons.mp ord
    by_cases pa : P a.1=true
    · have front : xs.Pairwise (fun u v=>P v.1=true → P u.1=true) := by
        apply pw.2.imp_of_mem
        intro u v um vm lt pv
        exact conv a.1 (by simp) u.1 (by simp [List.mem_map.mpr ⟨u,um,rfl⟩])
          v.1 (by simp [List.mem_map.mpr ⟨v,vm,rfl⟩]) (pw.1 u um) lt pa pv
      obtain ⟨post,eq⟩:=initial_filter (fun i:Slot=>P i.1) xs front
      exact ⟨[],post,by simpa [pa] using congrArg (List.cons a) eq⟩
    · have sub : Interval (fun i=>P i=true) (xs.map Prod.fst) := by
        intro u um v vm w wm
        exact conv u (by simp [um]) v (by simp [vm]) w (by simp [wm])
      obtain ⟨pre,post,eq⟩:=ih pw.2 sub
      exact ⟨a::pre,post,by simpa [pa] using congrArg (List.cons a) eq⟩

private theorem one_partial (m : SpineMatch) (ord : m.before.Ordered) (P : Nat→Bool)
    (conv : Interval (fun a=>P a=true) m.before.roots) :
    (m.links.filter (fun e=>!P e.1 && P e.2)).length ≤ 1 := by
  let bad (e:Nat×Nat):= !P e.1 && P e.2
  have ordered:= (m.charges_ordered ord).filter bad
  cases eq : m.links.filter bad with
  | nil=>simp
  | cons a tail=>
    cases tail with
    | nil=>simp
    | cons b bs=>
      rw [eq] at ordered
      have ab:= (List.pairwise_cons.mp ordered).1 b (by simp)
      have am : a∈m.links.filter bad:=by rw [eq];simp
      have bm : b∈m.links.filter bad:=by rw [eq];simp
      have ha:=List.mem_filter.mp am
      have hb:=List.mem_filter.mp bm
      have A:=m.links_inputs _ _ ha.1
      have B:=m.links_inputs _ _ hb.1
      have bx:=((m.consecutive hb.1).interior ord).2.2.1
      have pa : P a.2=true:=(Bool.and_eq_true_iff.mp ha.2).2
      have pb : P b.2=true:=(Bool.and_eq_true_iff.mp hb.2).2
      have off:= (Bool.and_eq_true_iff.mp hb.2).1
      have mid:=conv a.2 A.2 b.1 B.1 b.2 B.2 ab bx pa pb
      simp [mid] at off

private theorem right_end_count (m : SpineMatch) (ord : m.before.Ordered) (P : Nat→Bool)
    (conv : Interval (fun a=>P a=true) m.before.roots) :
    (m.links.filter (fun e=>P e.2)).length≤
      (m.links.filter (fun e=>P e.1 && P e.2)).length+1 := by
  have count (L : List (Nat×Nat)) :
      (L.filter (fun e=>P e.2)).length=
        (L.filter (fun e=>P e.1 && P e.2)).length+
        (L.filter (fun e=>!P e.1 && P e.2)).length := by
    induction L with
    | nil=>rfl
    | cons e xs ih=> cases h:P e.1 <;> cases k:P e.2 <;> simp [h,k] <;> omega
  have cut:=one_partial m ord P conv
  have totals:=count m.links
  omega

def marked (m : SpineMatch) (d : Nat) := bad d (m.slots.map Prod.snd)

theorem marked_budget (m : SpineMatch) (d : Nat) :
    d*(m.marked d).length≤2*(m.singles+m.links.length) := by
  simpa [marked,slot_holes] using bad_budget d (m.slots.map Prod.snd)

private theorem length_slots {α} (L : List (Option α)) :
    L.length=holes L+(pairs L).length := by
  induction L with
  | nil=>rfl
  | cons a h ih=>cases a <;> simp [holes,pairs] at ih ⊢ <;> omega

theorem tracked_regular (m : SpineMatch) (ord : m.before.Ordered) (P : Nat→Bool)
    (conv : Interval (fun a=>P a=true) m.before.roots) (d : Nat) {e : Nat×Nat}
    (win : e∈m.links) (left : P e.1=true) (right : P e.2=true) (regular : e∉m.marked d) :
    (m.before.roots.filter P).length ≤ (3*d+2)*(m.links.filter (fun a=>P a.1 && P a.2)).length := by
  let L:=m.slots
  let M:=L.filter (fun i=>P i.1)
  let W:=M.map Prod.snd
  have ordered : L.Pairwise (fun a b=>a.1<b.1) := by
    apply List.pairwise_map.mp
    rw [show L.map Prod.fst=m.before.roots from m.keys_slots]
    exact roots_ordered ord
  have c : Interval (fun x=>P x=true) (L.map Prod.fst):=by simpa [L,keys_slots] using conv
  obtain ⟨pre,post,parts⟩:=interval_filter P L ordered c
  have marks : pairs W=m.links.filter (fun a=>P a.2):=m.slot_pairs P
  have member : some e∈W := by
    have h : e∈pairs W := by rw [marks];simp [win,right]
    simpa [pairs] using h
  obtain ⟨u,v,atE⟩:=List.append_of_mem member
  have whole : m.slots.map Prod.snd=pre.map Prod.snd++u++some e::(v++post.map Prod.snd):=by
    have out:=congrArg (List.map Prod.snd) parts
    rw [List.map_append,List.map_append] at out
    change L.map Prod.snd=pre.map Prod.snd++W++post.map Prod.snd at out
    rw [atE] at out
    simpa [L,List.append_assoc] using out
  have safe : e∉bad d (pre.map Prod.snd++u++some e::(v++post.map Prod.snd)):=by simpa [marked,whole] using regular
  have shell:=window d (pre.map Prod.snd) u v (post.map Prod.snd) e safe
  rw [←atE] at shell
  have size : (m.before.roots.filter P).length=W.length:=by
    rw [←keys_slots]
    simp [W,M,L,List.filter_map,Function.comp_def]
  let keep:= m.links.filter (fun a=>P a.1 && P a.2)
  have counted : (pairs W).length≤keep.length+1 := marks ▸ right_end_count m ord P conv
  have non : 1≤keep.length := List.length_pos_iff.mpr (List.ne_nil_of_mem
    (show e∈keep from List.mem_filter.mpr ⟨win,by simp [left,right]⟩))
  have gas:=length_slots W
  change (m.before.roots.filter P).length≤(3*d+2)*keep.length
  rw [size]
  have grow:=Nat.mul_le_mul_left d (show (pairs W).length+1≤keep.length+2 by omega)
  nlinarith [Nat.mul_le_mul_left d non]

end DequeSplay.Relaxed.SpineMatch
