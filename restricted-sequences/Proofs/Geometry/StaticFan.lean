import Geometry.RawFan

/-! Local physical fan facts for a stack prepared by pushes and far probes,
then serviced by far probes and deletions which drop the near key before
scanning the survivors with any cutoff at most the dropped key's height.
Names are genuine death dates. -/
namespace DequeStaticFan
attribute [local instance] Classical.propDecidable

noncomputable abbrev stamp := DequeRawFan.lastBefore

structure Arm where
  key : Nat → Prop
  birth : Nat → Nat
  parent : Nat → Nat
  cut : Nat → Int
  Hit : Nat → Nat → Prop
  bornBefore : ∀ {x y}, key x → key y → birth x < y
  antitone : ∀ {x y}, key x → key y → x<y → birth y < birth x
  parentInfo : ∀ {p y}, key p → key y → p<y → p<parent p ∧ key (parent p) ∧ parent p≤y
  liveHit : ∀ {t x}, Hit t x → key x ∧ birth x<t ∧ t<x
  cutBound : ∀ {t}, key t → cut t ≤ (stamp (birth t) (fun s=>Hit s t) t:Int)
  nearHit : ∀ {t x}, key t → key x → birth x<t → t<x →
    (Hit t x ↔ cut t < (stamp (birth x) (fun s=>Hit s x) t:Int) ∧
      ∀ y, key y → birth y<t → t<y → y<x →
        stamp (birth y) (fun s=>Hit s y) t < stamp (birth x) (fun s=>Hit s x) t)
  farHigher : ∀ {t x y}, ¬key t → Hit t x → key y → birth y<t → t<y → x<y →
    stamp (birth y) (fun s=>Hit s y) t < stamp (birth x) (fun s=>Hit s x) t

namespace Arm
variable (A : Arm)

def Alive (t x : Nat) : Prop := A.key x ∧ A.birth x<t ∧ t<x
noncomputable abbrev Ht (t x : Nat) : Nat := stamp (A.birth x) (fun s=>A.Hit s x) t
def AdjAt (t p z : Nat) : Prop :=
  p<z ∧ A.Hit t p ∧ A.Hit t z ∧ ∀w,p<w→w<z→¬A.Hit t w
def Adj (p z : Nat) : Prop := ∃ t,A.AdjAt t p z
def Record (p w : Nat) : Prop :=
  A.key w ∧ p<w ∧ ∀x,A.key x→p<x→x<w→A.Ht p x<A.Ht p w
noncomputable def rowFor (p z : Nat) := if A.Hit p z then p else A.parent p

theorem live {t x} (h:A.Hit t x) : A.Alive t x := A.liveHit h
theorem survives {p x} (kp:A.key p) (kx:A.key x) (px:p<x) : A.Alive p x :=
  ⟨kx,A.bornBefore kx kp,px⟩
theorem near_iff {t x} (kt:A.key t) (lx:A.Alive t x) :
 A.Hit t x ↔ A.cut t<(A.Ht t x:Int) ∧ ∀y,A.Alive t y→y<x→A.Ht t y<A.Ht t x := by
 constructor
 · intro yes; obtain ⟨cut,rec⟩ := (A.nearHit kt lx.1 lx.2.1 lx.2.2).mp yes
   exact ⟨cut,fun y ly yx=>rec y ly.1 ly.2.1 ly.2.2 yx⟩
 · rintro ⟨cut,rec⟩; exact (A.nearHit kt lx.1 lx.2.1 lx.2.2).mpr
     ⟨cut,fun y ky by' ty yx=>rec y ⟨ky,by',ty⟩ yx⟩
theorem old {x t} : A.birth x≤A.Ht t x := by
 induction t with
 | zero=>exact Nat.le_refl _
 | succ t ih=>
   change A.birth x≤(if A.Hit t x then max (A.Ht t x) t else A.Ht t x)
   split <;> omega
theorem clock {t x} (lx:A.Alive t x) : A.Ht t x<t := by
 have limit (v:Nat) : A.Ht v x≤max (A.birth x) (v-1) := by
   induction v with
   | zero=>simp [Ht,stamp,DequeRawFan.lastBefore]
   | succ v ih=>
     change (if A.Hit v x then max (A.Ht v x) v else A.Ht v x)≤max (A.birth x) (v+1-1)
     split <;> omega
 have := lx.2.1; have := limit t; omega
theorem monotone {t u x} (tu:t≤u) : A.Ht t x≤A.Ht u x := by
 induction u with
 | zero=>
   have h:t=0 := by omega
   exact h ▸ Nat.le_refl _
 | succ u ih=>
   by_cases same:t=u+1
   · subst t; exact Nat.le_refl _
   · have low := ih (by omega)
     change A.Ht t x≤(if A.Hit u x then max (A.Ht u x) u else A.Ht u x)
     split <;> omega
theorem stamped {u t x} (h:A.Hit u x) (ut:u<t) : u≤A.Ht t x := by
 have first : u≤A.Ht (u+1) x := by
   change u≤(if A.Hit u x then max (A.Ht u x) u else A.Ht u x)
   simp only [ite_eq_left h]
   exact Nat.le_max_right _ _
 exact Nat.le_trans first (A.monotone (by omega))
theorem stamp_hit {t x} (h:A.birth x<A.Ht t x) : A.Hit (A.Ht t x) x := by
 induction t with
 | zero=>simp [Ht,stamp,DequeRawFan.lastBefore] at h
 | succ t ih=>
   change A.birth x<(if A.Hit t x then max (A.Ht t x) t else A.Ht t x) at h
   change A.Hit (if A.Hit t x then max (A.Ht t x) t else A.Ht t x) x
   by_cases ht : A.Hit t x
   · have lt:=A.clock (A.live ht); simp [ht,Nat.le_of_lt lt]
   · simpa [ht] using ih (by simpa [ht] using h)

theorem frozen {u v w} (stop : ∀s,u≤s→s<v→¬A.Hit s w) (uv:u≤v) : A.Ht v w=A.Ht u w := by
 induction v with
 | zero=>
   have eq:u=0 := by omega
   rw [eq]
 | succ v ih=>
   by_cases same:u=v+1
   · subst u; rfl
   · have eq:=ih (fun s us sv=>stop s us (by omega)) (by omega)
     change (if A.Hit v w then max (A.Ht v w) v else A.Ht v w)=A.Ht u w
     simp [stop v (by omega) (by omega),eq]

theorem far_lt {t x y} (nf:¬A.key t) (hx:A.Hit t x) (ly:A.Alive t y) (xy:x<y) :
 A.Ht t y<A.Ht t x := A.farHigher nf hx ly.1 ly.2.1 ly.2.2 xy

/-- Once both bounding keys have been touched, their surviving interior is
inaccessible until the nearer key is actually discarded. -/
theorem sealed {u p e w} (ph:A.Hit u p) (eh:A.Hit u e) (kw:A.key w) (pw:p<w) (we:w<e) :
 ∀ t,u<t→t≤p→A.Ht t w=A.Ht (u+1) w ∧ (t<p→¬A.Hit t w) := by
 have lp:=A.live ph; have le':=A.live eh
 have bu:A.birth w<u:=Nat.lt_trans (A.antitone lp.1 kw pw) lp.2.1
 have wu:A.Alive u w:=⟨kw,bu,by have:=lp.2.2; omega⟩
 have top:A.Ht (u+1) w≤u := by
   change (if A.Hit u w then max (A.Ht u w) u else A.Ht u w)≤u
   have:=A.clock wu; split <;> omega
 intro t
 induction t with
 | zero=>omega
 | succ t ih=>
   intro ut tp
   have eq:A.Ht (t+1) w=A.Ht (u+1) w := by
     by_cases same:t=u
     · subst t; rfl
     · obtain ⟨eq,no⟩:=ih (by omega) (by omega)
       change (if A.Hit t w then max (A.Ht t w) t else A.Ht t w)=A.Ht (u+1) w
       simp [no (by omega),eq]
   refine ⟨eq,?_⟩
   intro tp' hit
   by_cases near:A.key (t+1)
   · have pr:A.Alive (t+1) p:=⟨lp.1,by have:=lp.2.1; omega,tp'⟩
     have low:=((A.near_iff near (A.live hit)).mp hit).2 p pr pw
     have hi:=A.stamped ph ut; omega
   · have er:A.Alive (t+1) e:=⟨le'.1,by have:=le'.2.1; omega,by omega⟩
     have low:=A.far_lt near hit er we
     have hi:=A.stamped eh ut; omega

theorem cold {u p e w} (edge:A.AdjAt u p e) (kw:A.key w) (pw:p<w) (we:w<e) :
 A.Ht p w<u := by
 obtain ⟨_,ph,eh,skip⟩:=edge
 have lp:=A.live ph
 have eq: A.Ht (u+1) w=A.Ht u w := by
   change (if A.Hit u w then max (A.Ht u w) u else A.Ht u w)=A.Ht u w
   simp [skip w pw we]
 have wu:A.Alive u w:=⟨kw,Nat.lt_trans (A.antitone lp.1 kw pw) lp.2.1,by have:=lp.2.2; omega⟩
 rw [(A.sealed ph eh kw pw we p lp.2.2 (Nat.le_refl _)).1,eq]
 exact A.clock wu

theorem neighbor_record {u p z} (edge:A.AdjAt u p z) :
 A.Record p z ∧ A.birth p<A.Ht p z := by
 have lp:=A.live edge.2.1; have lz:=A.live edge.2.2.1
 have hot:=A.stamped edge.2.2.1 lp.2.2
 refine ⟨⟨lz.1,edge.1,?_⟩,by have:=lp.2.1; omega⟩
 intro x kx px xz
 have:=A.cold edge kx px xz; omega

theorem neighbor_dates {p c e t v} (pc:A.AdjAt t p c) (pe:A.AdjAt v p e) (ce:c<e) : t<v := by
 have lp:=A.live pc.2.1
 by_cases same:t=v
 · subst t; exact False.elim (pe.2.2.2 c pc.1 ce pc.2.2.1)
 by_cases vt:v<t
 · have q:=A.sealed pe.2.1 pe.2.2.1 (A.live pc.2.2.1).1 pc.1 ce t vt (by have:=lp.2.2; omega)
   exact False.elim (q.2 lp.2.2 pc.2.2.1)
 · omega

theorem crossing_after {u v a b c d} (ac:A.AdjAt u a c) (bd:A.AdjAt v b d)
  (ab:a<b) (bc:b<c) (cd:c<d) : a≤v := by
 have la:=A.live ac.2.1; have lb:=A.live bd.2.1
 by_cases vu:v<u
 · have quiet:=A.sealed bd.2.1 bd.2.2.1 (A.live ac.2.2.1).1 bc cd u vu (by have:=la.2.2; omega)
   exact False.elim (quiet.2 (by have:=la.2.2; omega) ac.2.2.1)
 by_cases eq:v=u
 · subst v; exact False.elim (ac.2.2.2 b ab bc bd.2.1)
 by_cases av:a≤v
 · exact av
 · have quiet:=A.sealed ac.2.1 ac.2.2.1 lb.1 ab bc v (by omega) (by omega)
   exact False.elim (quiet.2 (by omega) bd.2.1)

theorem reconstruct {p w e v} (edge:A.AdjAt v p e) (we:w<e) (rec:A.Record p w)
    (above:A.birth p<A.Ht p w) : A.AdjAt (A.Ht p w) p w := by
 let h:=A.Ht p w
 obtain ⟨kw,pw,gap⟩:=rec
 have lp:=A.live edge.2.1
 have hv:h<v:=A.cold edge kw pw we
 have hb:A.birth p<h:=above
 have bw:=A.antitone lp.1 kw pw
 have wh:A.Hit h w:=A.stamp_hit (by change A.birth w<h; omega)
 have held : ∀s,h<s→s≤v→A.Ht s w=h := by
   intro s hs sv
   have hi:A.Ht s w≤h:=A.monotone (by have:=lp.2.2; omega)
   have lo:=A.stamped wh hs; omega
 have force : ∀s,h<s→s≤v→A.Hit s p→h≤A.Ht s p := by
   intro s hs sv ps
   have ws:A.Alive s w:=⟨kw,by omega,by have:=lp.2.2; omega⟩
   have fixed:=held s hs sv
   by_cases near:A.key s
   · apply Classical.byContradiction; intro fail
     have test:=(A.near_iff near (A.live ps)).mp ps
     have seen:A.Hit s w:=(A.near_iff near ws).mpr (by
       refine ⟨by have:=test.1; omega,?_⟩
       intro x lx xw
       by_cases xp:x<p
       · have:=test.2 x lx xp; omega
       by_cases same:x=p
       · subst x; omega
       have low:A.Ht p x<h:=gap x lx.1 (by omega) xw
       have mo:=A.monotone (x:=x) (by have:=lp.2.2; omega : s≤p)
       omega)
     have hi:A.Ht p w≥s:=A.stamped seen (by have:=lp.2.2; omega)
     change s≤h at hi; omega
   · have:=A.far_lt near ps ws pw; omega
 have climb : ∀s,h<s→s≤v→h≤A.Ht s p→A.Hit h p := by
   intro s
   induction s using Nat.strongRecOn with
   | ind s ih =>
     intro hs sv prev
     have ps:A.Alive s p:=⟨lp.1,by omega,by have:=lp.2.2; omega⟩
     let b:=A.Ht s p
     have bs:b<s:=A.clock ps
     have hb':h≤b:=prev
     have yes:A.Hit b p:=A.stamp_hit (by change A.birth p<b; omega)
     by_cases eq:b=h
     · simpa [eq] using yes
     · exact ih b bs (by omega) (by omega) (force b (by omega) (by omega) yes)
 have ph:=climb v hv (Nat.le_refl _) (force v hv (Nat.le_refl _) edge.2.1)
 refine ⟨pw,ph,wh,?_⟩
 intro q pq qw hit
 have hi:=A.stamped hit (by have:=lp.2.2; omega : h<p)
 have lo:A.Ht p q<h:=gap q (A.live hit).1 pq qw
 omega

theorem record_test {p z} (kp:A.key p) (rec:A.Record p z) :
 A.Hit p z ↔ A.cut p<(A.Ht p z:Int) := by
 have ready:=A.near_iff kp (A.survives kp rec.1 rec.2.1)
 constructor
 · intro yes; exact (ready.mp yes).1
 · intro yes; exact ready.mpr ⟨yes,fun x lx xz=>rec.2.2 x lx.1 lx.2.2 xz⟩

theorem own_mono {p c z} (pc:A.Adj p c) (pz:A.Adj p z) (cz:c<z) (hit:A.Hit p c) : A.Hit p z := by
 obtain ⟨t,ac⟩:=pc; obtain ⟨u,az⟩:=pz
 have kp:=(A.live ac.2.1).1
 have test:=(A.record_test kp (A.neighbor_record ac).1).mp hit
 have record:=(A.neighbor_record az).1
 have lt:=record.2.2 c (A.live ac.2.2.1).1 ac.1 cz
 apply (A.record_test kp record).mpr
 omega

noncomputable def kind (p z:Nat) : Nat := if z=A.parent p then 0 else if A.Hit p z then 1 else 2

theorem kind_lt_three (p z:Nat) : A.kind p z<3 := by
 unfold kind; split
 · decide
 · split <;> decide

theorem kind_between {p c w z} (pc:A.Adj p c) (pw:A.Adj p w) (pz:A.Adj p z)
 (cw:c<w) (wz:w<z) (same:A.kind p c=A.kind p z) : A.kind p w=A.kind p z := by
 obtain ⟨t,ac⟩:=pc
 have rc:=(A.parentInfo (A.live ac.2.1).1 (A.live ac.2.2.1).1 ac.1).2.2
 have nw:w≠A.parent p:=by omega
 have nz:z≠A.parent p:=by omega
 unfold kind at same ⊢
 by_cases nc:c=A.parent p
 · simp [nc,nz] at same; split at same <;> contradiction
 simp only [nc,nw,nz,ite_false] at same ⊢
 by_cases hc:A.Hit p c
 · have hw:=A.own_mono ⟨_,ac⟩ pw cw hc
   have hz:=A.own_mono pw pz wz hw
   simp [hw,hz]
 · have hz:¬A.Hit p z:=by intro hz; simp [hc,hz] at same
   have hw:¬A.Hit p w:=fun yes=>hz (A.own_mono pw pz wz yes)
   simp [hw,hz]

theorem no_key_between {p e s} (kp:A.key p) (_ke:A.key e) (_pe:p<e) (ps:p<s) (sr:s<A.parent p) :
 ¬A.key s := by
 intro ks
 have:= (A.parentInfo kp ks ps).2.2
 omega

/-- A neighbor z missed on the donor's removal shields every old, colder
position between p and z from far scans until the parent row. -/
theorem missed_prefix {u p z} (edge:A.AdjAt u p z) (skip:¬A.Hit p z) {x}
  (kx:A.key x) (px:p<x) (xz:x<z) :
  ∀ t,p≤t→t≤A.parent p→A.Ht t x=A.Ht p x ∧ (t<A.parent p→¬A.Hit t x) := by
 have kp:=(A.live edge.2.1).1
 have kz:=(A.live edge.2.2.1).1
 have pr:=A.parentInfo kp kz edge.1
 have record:=(A.neighbor_record edge).1
 have cut:=mt (A.record_test kp record).mpr skip
 have lt:=record.2.2 x kx px xz
 have low:=A.cold edge kx px xz
 have pu:=(A.live edge.2.1).2.2
 intro t
 induction t with
 | zero=>
   intro pt tr; have eq:p=0:=by omega
   subst p
   exact ⟨rfl,fun _ h=>by have:=(A.live edge.2.1).2.2; omega⟩
 | succ t ih=>
   intro pt tr
   have eq:A.Ht (t+1) x=A.Ht p x:=by
     by_cases first:p=t+1
     · rw [first]
     · obtain ⟨same,no⟩:=ih (by omega) (by omega)
       change (if A.Hit t x then max (A.Ht t x) t else A.Ht t x)=A.Ht p x
       simp [no (by omega),same]
   refine ⟨eq,?_⟩
   intro sr hit
   by_cases onrow:t+1=p
   · rw [onrow] at hit
     have:=((A.near_iff kp (A.live hit)).mp hit).1
     omega
   · have nf:=A.no_key_between kp kz edge.1 (by omega : p<t+1) sr
     have lz:A.Alive (t+1) z:=⟨kz,by have:=A.bornBefore kz kp; omega,by omega⟩
     have hi:=A.stamped edge.2.2.1 (by omega : u<t+1)
     have too:=A.far_lt nf hit lz xz
     omega

theorem parent_hit_of_miss {u p z} (edge:A.AdjAt u p z) (miss:¬A.Hit p z)
 (rz:A.parent p<z) : A.Hit (A.parent p) z := by
 have kp:=(A.live edge.2.1).1; have kz:=(A.live edge.2.2.1).1
 obtain ⟨pr,kr,_⟩:=A.parentInfo kp kz edge.1
 have record:=(A.neighbor_record edge).1
 have frozenAt (x) (kx:A.key x) (px:p<x) (xz:x<z) :=
   (A.missed_prefix edge miss kx px xz (A.parent p) (by omega) (Nat.le_refl _)).1
 have bound:=A.cutBound kr
 change A.cut (A.parent p)≤(A.Ht (A.parent p) (A.parent p):Int) at bound
 have coldR:=record.2.2 _ kr pr rz
 have eqR:=frozenAt _ kr pr rz
 have hz:=A.monotone (x:=z) (Nat.le_of_lt pr)
 apply (A.near_iff kr (A.survives kr kz rz)).mpr
 refine ⟨by omega,?_⟩
 intro x lx xz
 have px:p<x:=by have:=lx.2.2; omega
 have eq:=frozenAt x lx.1 px xz; have cold:=record.2.2 x lx.1 px xz; omega

theorem delivered_hit {p z} (pz:A.Adj p z) (rz:A.parent p<z) : A.Hit (A.rowFor p z) z := by
 obtain ⟨u,edge⟩:=pz
 unfold rowFor; split
 · assumption
 · exact A.parent_hit_of_miss edge (by assumption) rz

/-- Two distinct entries of one run are both beyond the first survivor and
have the same delivery choice. -/
theorem same_kind_info {p c z} (pc:A.Adj p c) (pz:A.Adj p z) (cz:c<z)
 (same:A.kind p c=A.kind p z) :
 A.parent p<c ∧ A.parent p<z ∧ (A.Hit p c ↔ A.Hit p z) ∧ A.rowFor p c=A.rowFor p z := by
 obtain ⟨u,ac⟩:=pc; obtain ⟨v,az⟩:=pz
 have rc:=(A.parentInfo (A.live ac.2.1).1 (A.live ac.2.2.1).1 ac.1).2.2
 have nz:z≠A.parent p:=by omega
 have nc:c≠A.parent p:=by
   intro eq; simp [kind,eq,nz] at same
   split at same <;> contradiction
 have sh:=same
 simp only [kind,nc,nz,ite_false] at sh
 refine ⟨by omega,by omega,?_,?_⟩
 · by_cases hc:A.Hit p c <;> by_cases hz:A.Hit p z <;> simp_all
 · unfold rowFor
   by_cases hc:A.Hit p c <;> by_cases hz:A.Hit p z <;> simp_all

theorem rowFor_choice (p z:Nat) : A.rowFor p z=p ∨ A.rowFor p z=A.parent p := by
 unfold rowFor; split <;> simp_all

theorem delivered {p c z} (pc:A.Adj p c) (pz:A.Adj p z) (cz:c<z)
 (same:A.kind p c=A.kind p z)
 (consecutive:∀w,c<w→w<z→¬A.Adj p w) : A.AdjAt (A.rowFor p z) c z := by
 obtain ⟨rc,rz,sameHit,sameRow⟩:=A.same_kind_info pc pz cz same
 have hc:=A.delivered_hit pc rc; rw [sameRow] at hc
 have hz:=A.delivered_hit pz rz
 obtain ⟨u,ac⟩:=pc; obtain ⟨v,az⟩:=pz
 have kp:=(A.live ac.2.1).1; have kc:=(A.live ac.2.2.1).1; have kz:=(A.live az.2.2.1).1
 have record:=(A.neighbor_record ac)
 refine ⟨cz,hc,hz,?_⟩
 intro w cw wz hit
 have kw:=(A.live hit).1
 have pw:p<w:=by have:=ac.1; omega
 apply consecutive w cw wz
 by_cases own:A.Hit p z
 · have eq:A.rowFor p z=p:=by simp [rowFor,own]
   rw [eq] at hit hc
   have sorted:=(A.near_iff kp (A.live hit)).mp hit |>.2
   have hi:=sorted c (A.live hc) cw
   exact ⟨_,A.reconstruct az wz ⟨kw,pw,fun x kx px xw=>sorted x (A.survives kp kx px) xw⟩
     (by have:=record.2; omega)⟩
 · have eq:A.rowFor p z=A.parent p:=by simp [rowFor,own]
   rw [eq] at hit hc
   have pr:=A.parentInfo kp kz az.1
   have sorted:=((A.near_iff pr.2.1 (A.live hit)).mp hit).2
   have freeze (x) (kx:A.key x) (px:p<x) (xz:x<z) :=
     (A.missed_prefix az own kx px xz (A.parent p) (by have:=pr.1; omega) (Nat.le_refl _)).1
   have eqc:=freeze c kc ac.1 cz; have eqw:=freeze w kw pw wz
   have hi:=sorted c (A.live hc) cw
   have above:A.birth p<A.Ht p w:=by have:=record.2; omega
   refine ⟨_,A.reconstruct az wz ⟨kw,pw,?_⟩ above⟩
   intro x kx px xw
   by_cases rx:A.parent p<x
   · have eqx:=freeze x kx px (by omega)
     have lt:=sorted x (A.survives pr.2.1 kx rx) xw
     omega
   · have lt:=record.1.2.2 x kx px (by omega)
     omega

theorem local_exclusion {p b c z e} (pb:p<b) (bc:b<c) (cz:c<z) (ze:z<e)
 (pc:A.Adj p c) (pe:A.Adj p e) (same:A.kind p c=A.kind p e) (bz:A.Adj b z) : False := by
 obtain ⟨rc,re,sameHit,sameRow⟩:=A.same_kind_info pc pe (by omega) same
 obtain ⟨u,ac⟩:=pc; obtain ⟨w,ae⟩:=pe; obtain ⟨v,edge⟩:=bz
 have kp:=(A.live ac.2.1).1; have kc:=(A.live ac.2.2.1).1
 have kb:=(A.live edge.2.1).1; have kz:=(A.live edge.2.2.1).1
 have pv:=A.crossing_after ac edge pb bc cz
 have atc:=A.delivered_hit ⟨u,ac⟩ rc; rw [sameRow] at atc
 have ate:=A.delivered_hit ⟨w,ae⟩ re
 let row:=A.rowFor p e
 have co_c:A.Hit row c:=atc; have co_e:A.Hit row e:=ate
 by_cases date:v=p
 · subst v
   have record:=(A.neighbor_record ac).1
   have cut:=((A.near_iff kp (A.live edge.2.1)).mp edge.2.1).1
   have lt:=record.2.2 b kb pb bc
   have forced:A.Hit p c:=(A.record_test kp record).mpr (by omega)
   exact edge.2.2.2 c bc cz forced
 by_cases early:v<row
 · have miss:¬A.Hit p e:=by
     intro yes
     have rp:row=p:=by simp [row,rowFor,yes]
     omega
   have eq:row=A.parent p:=by simp [row,rowFor,miss]
   exact ((A.missed_prefix ae miss kz (by omega) ze v pv (by omega)).2 (by omega)) edge.2.2.1
 by_cases equal:v=row
 · rw [equal] at edge
   exact edge.2.2.2 c bc cz co_c
 · have vb:=(A.live edge.2.1).2.2
   exact ((A.sealed co_c co_e kz cz ze v (by omega) (by omega)).2 (by omega)) edge.2.2.1

/-- A local elbow within one physical run, even though two different runs
of a donor need not satisfy the global exclusion. -/
theorem local_elbow {p c z e} (pc:A.Adj p c) (pz:A.Adj p z) (pe:A.Adj p e)
 (cz:c<z) (ze:z<e) (sc:A.kind p c=A.kind p z) (se:A.kind p z=A.kind p e)
 (consecutive:∀w,c<w→w<z→¬A.Adj p w) :
 A.Adj c z ∧ ∀b,p<b→b<c→¬A.Adj b z :=
 ⟨⟨_,A.delivered pc pz cz sc consecutive⟩,
   fun _ pb bc bz=>A.local_exclusion pb bc cz ze pc pe (sc.trans se) bz⟩

/-- Once the source has been dropped, a farther high key shields any
skipped lower key through the next deletion. -/
theorem far_wait {p z e} (kp:A.key p) (kz:A.key z) (ke:A.key e)
 (pz:p<z) (ze:z<e) (miss:¬A.Hit p z) (low:A.Ht p z≤A.Ht p e) :
 ∀t,p≤t→t≤A.parent p→A.Ht t z=A.Ht p z ∧ (t<A.parent p→¬A.Hit t z) := by
 have pr:=A.parentInfo kp kz pz
 intro t
 induction t with
 | zero=>
   intro pt _; have eq:p=0:=by omega
   subst p; exact ⟨rfl,fun _=>miss⟩
 | succ t ih=>
   intro pt tr
   have eq:A.Ht (t+1) z=A.Ht p z:=by
     by_cases first:p=t+1
     · rw [first]
     · obtain ⟨same,no⟩:=ih (by omega) (by omega)
       change (if A.Hit t z then max (A.Ht t z) t else A.Ht t z)=A.Ht p z
       simp [no (by omega),same]
   refine ⟨eq,?_⟩
   intro sr hit
   by_cases onrow:t+1=p
   · rw [onrow] at hit; exact miss hit
   · have nf:=A.no_key_between kp kz pz (by omega : p<t+1) sr
     have le':A.Alive (t+1) e:=⟨ke,by have:=A.bornBefore ke kp; omega,by have:=pr.2.2; omega⟩
     have high:=A.monotone (x:=e) pt
     have too:=A.far_lt nf hit le' ze
     omega

theorem updated_height {q x} (yes:A.Hit q x) : A.Ht (q+1) x=q := by
 have below:=A.clock (A.live yes)
 change (if A.Hit q x then max (A.Ht q x) q else A.Ht q x)=q
 simp [yes,Nat.le_of_lt below]

theorem next_return {r c z e} (edge:A.AdjAt r c z) (he:A.Hit r e)
 (ze:z<e) (rz:A.parent c<z) :
 ∃s, (s=c ∨ s=A.parent c) ∧ A.key s ∧ A.Hit s z ∧ r<s ∧
   ∀t,r<t→t<s→¬A.Hit t z := by
 have kc:=(A.live edge.2.1).1; have kz:=(A.live edge.2.2.1).1; have ke:=(A.live he).1
 have rc:=(A.live edge.2.1).2.2
 have pr:=A.parentInfo kc kz edge.1
 have early:=A.sealed edge.2.1 he kz edge.1 ze
 by_cases own:A.Hit c z
 · exact ⟨c,Or.inl rfl,kc,own,rc,fun t rt tc=>(early t rt (by omega)).2 tc⟩
 · have hz:=A.parent_hit_of_miss edge own rz
   have eq:= (early c rc (Nat.le_refl _)).1
   have updated:=A.updated_height edge.2.2.1; have top:=A.stamped he rc
   have low:A.Ht c z≤A.Ht c e:=by omega
   refine ⟨A.parent c,Or.inr rfl,pr.2.1,hz,by omega,?_⟩
   intro t rt ts
   by_cases tc:t<c
   · exact (early t rt (by omega)).2 tc
   · exact (A.far_wait kc kz ke edge.1 ze own low t (by omega) (by omega)).2 ts

theorem site_height_bound {p c z e u v} (pc:A.AdjAt u p c) (pz:A.Adj p z) (pe:A.AdjAt v p e)
 (cz:c<z) (ze:z<e) (same:A.kind p z=A.kind p e) :
 u≤A.Ht (A.rowFor p z) c ∧ A.Ht (A.rowFor p z) z<v ∧ v<p := by
 have kp:=(A.live pc.2.1).1; have kz:=(A.live (Exists.choose_spec pz).2.2.1).1
 have up:=(A.live pc.2.1).2.2; have vp:=(A.live pe.2.1).2.2
 have pr:=A.parentInfo kp kz (by have:=pc.1; omega)
 have cold:=A.cold pe kz (by have:=pc.1; omega) ze
 by_cases yes:A.Hit p z
 · simp only [rowFor,ite_eq_left yes]
   exact ⟨A.stamped pc.2.2.1 up,cold,vp⟩
 · have exactHit:=(A.same_kind_info pz ⟨v,pe⟩ ze same).2.2.1
   have ne:=mt exactHit.mpr yes
   have frozenAt:= (A.missed_prefix pe ne kz (by have:=pc.1; omega) ze (A.parent p) (by have:=pr.1; omega) (Nat.le_refl _)).1
   simp only [rowFor,ite_eq_right_iff.mpr (fun h=>False.elim (yes h))]
   exact ⟨A.stamped pc.2.2.1 (by have:=pr.1; omega),frozenAt ▸ cold,vp⟩

theorem crossing_strict {u v a b c d} (ac:A.AdjAt u a c) (bd:A.AdjAt v b d)
  (ab:a<b) (bc:b<c) (cd:c<d) : a<v := by
 have weak:=A.crossing_after ac bd ab bc cd
 apply Classical.byContradiction; intro fail
 have eq:v=a:=by omega
 subst v
 have ka:=(A.live ac.2.1).1
 have record:=(A.neighbor_record ac).1
 have cut:=((A.near_iff ka (A.live bd.2.1)).mp bd.2.1).1
 have low:=record.2.2 b (A.live bd.2.1).1 ab bc
 have seen:=(A.record_test ka record).mpr (by omega)
 exact bd.2.2.2 c bc cd seen

end Arm
end DequeStaticFan
