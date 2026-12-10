import Geometry.UnderArm
import Geometry.StaticFan

/-! The local two-run fan theorem for the actual stack recurrence. -/
namespace DequeUnder.Arm
attribute [local instance] Classical.propDecidable

variable (A : DequeUnder.Arm)

def stackParent (x:Nat) : Nat := (A.keys (x+1)).head?.getD 0

def nearCut (t:Nat) : Int := match A.op t with | .near k=>k | _=>0

theorem previous_height (x t:Nat) :
    DequeRawFan.lastBefore (A.birth x) (fun s=>A.Touch x s) t=A.before x t := by
 induction t with
 | zero=>simp [DequeRawFan.lastBefore,A.initial]
 | succ t ih=>
   by_cases hit:A.Touch x t
   · have old:=A.fresh (A.touch_live hit)
     rw [DequeRawFan.lastBefore,ite_eq_left hit,ih,Nat.max_eq_right (Nat.le_of_lt old),A.update,ite_eq_left hit]
   · rw [DequeRawFan.lastBefore,ite_eq_right hit,ih,A.update,ite_eq_right hit]

theorem all_born {x y} (hx:A.birth x<x) (hy:A.birth y<y) : A.birth x<y := by
 obtain ⟨_,near⟩:=A.death_near hy
 exact A.static near (A.born_push hx)

theorem older_parent {p y} (hp:A.birth p<p) (hy:A.birth y<y) (py:p<y) :
 p<A.stackParent p ∧ A.birth (A.stackParent p)<A.stackParent p ∧ A.stackParent p≤y := by
 have born:=A.all_born hy hp
 have alive:A.Live y (p+1):=⟨by omega,by omega⟩
 have has:=A.inventory.mpr alive
 cases shape:A.keys (p+1) with
 | nil=>simp [shape] at has
 | cons g tail=>
   have eq:A.stackParent p=g:=by simp [stackParent,shape]
   rw [eq]
   have lg:A.Live g (p+1):=A.inventory.mp (by simp [shape])
   have pg:p<g:=lg.2
   have ord:=A.sorted (p+1); rw [shape] at ord has
   refine ⟨pg,by have:=lg.1; omega,?_⟩
   obtain same | mem:=List.mem_cons.mp has
   · omega
   · exact Nat.le_of_lt ((List.pairwise_cons.mp ord).1 y mem)

noncomputable def raw : DequeStaticFan.Arm where
 key x:=A.birth x<x
 birth:=A.birth
 parent:=A.stackParent
 cut:=A.nearCut
 Hit t x:=A.Touch x t
 bornBefore:=A.all_born
 antitone:=fun {x y} hx hy xy=>A.nesting (x:=x) (y:=y) (t:=x) ⟨hx,Nat.le_refl _⟩
    ⟨A.all_born hy hx,Nat.le_of_lt xy⟩ xy
 parentInfo:=A.older_parent
 liveHit:=by
   intro t x hit
   obtain ⟨b,d⟩:=A.touch_live hit
   refine ⟨by omega,b,?_⟩
   rcases hit with ⟨_,_,_,strict,_⟩|far
   · exact strict
   · exact (A.far_live far).2
 cutBound:=by
   intro t kt
   obtain ⟨k,op⟩:=A.death_near kt
   have ed:=A.edit t; simp only [op] at ed
   simpa only [nearCut,op,DequeStaticFan.stamp,A.previous_height] using ed.2
 nearHit:=by
   intro t x kt _ bx tx
   obtain ⟨k,op⟩:=A.death_near kt
   simp only [nearCut,op,DequeStaticFan.stamp,A.previous_height]
   constructor
   · intro hit
     rcases hit with ⟨k',op',_,_,cut,sorted⟩ | ⟨_,far,_⟩
     · rw [op] at op'; obtain rfl:=DequeUnder.Op.near.inj op'
       exact ⟨cut,fun y _ by' ty yx=>sorted y ⟨by',Nat.le_of_lt ty⟩ ty yx⟩
     · rw [op] at far; contradiction
   · rintro ⟨cut,sorted⟩
     refine Or.inl ⟨k,op,⟨bx,Nat.le_of_lt tx⟩,tx,cut,?_⟩
     intro y ly ty yx
     exact sorted y (by have:=ly.1; omega) ly.1 ty yx
 farHigher:=by
   intro t x y nf hit _ by' ty xy
   rcases hit with ⟨_,near,_⟩|⟨_,_,_,_,far⟩
   · exact False.elim (nf (A.near_source near).1)
   · simpa only [DequeStaticFan.stamp,A.previous_height] using far y ⟨by',Nat.le_of_lt ty⟩ xy

@[simp] theorem raw_height (t x:Nat) : A.raw.Ht t x=A.before x t:=A.previous_height x t
@[simp] theorem raw_hit {t x} : A.raw.Hit t x ↔ A.Touch x t:=Iff.rfl
@[simp] theorem raw_key {x} : A.raw.key x ↔ A.birth x<x:=Iff.rfl

theorem near_of_key_touch {x t} (real:A.raw.key t) (touch:A.Touch x t) : A.Near x t := by
 obtain ⟨_,op⟩:=A.death_near real
 rcases touch with hit|⟨_,far,_⟩
 · exact hit
 · rw [op] at far; contradiction

theorem latest_unchanged {r s z} (rs:r<s) (atRow:A.Near z r)
 (none:∀t,r<t→t<s→¬A.Touch z t) : A.latestFar z s=A.latestFar z r := by
 induction s with
 | zero=>omega
 | succ t ih=>
   have nf:¬A.Far z t:=by
     intro far
     by_cases same:t=r
     · subst t; obtain ⟨_,n,_⟩:=atRow; obtain ⟨_,f,_⟩:=far; rw [n] at f; contradiction
     · exact none t (by omega) (by omega) (Or.inr far)
   rw [latestFar,ite_eq_right nf]
   by_cases same:t=r
   · rw [same]
   · exact ih (by omega) (fun q rq qt=>none q rq (by omega))

theorem site_contact {p c z e u v} (pc:A.raw.AdjAt u p c) (pz:A.raw.Adj p z) (pe:A.raw.AdjAt v p e)
 (cz:c<z) (ze:z<e) (sc:A.raw.kind p c=A.raw.kind p z) (se:A.raw.kind p z=A.raw.kind p e)
 (consecutive:∀w,c<w→w<z→¬A.raw.Adj p w) :
 let r:=A.raw.rowFor p z
 let f:=A.latestFar z r
 (r=p ∨ r=A.stackParent p) ∧ A.Near z r ∧ A.Far z f ∧
   u<f ∧ f<v ∧ v<p ∧ A.birth r<f := by
 let r:=A.raw.rowFor p z
 have adj:A.raw.AdjAt r c z:=A.raw.delivered ⟨u,pc⟩ pz cz sc consecutive
 have ends:=A.raw.same_kind_info pz ⟨v,pe⟩ ze se
 have eHit:=A.raw.delivered_hit ⟨v,pe⟩ ends.2.1
 rw [← ends.2.2.2] at eHit
 let f:=A.latestFar z r
 have kp:=(A.raw.live pc.2.1).1
 have kz:=(A.raw.live adj.2.2.1).1
 have rchoice:=A.raw.rowFor_choice p z
 have pr:=A.raw.parentInfo kp kz (Exists.choose_spec pz).1
 have kr:A.raw.key r:=by
   rcases rchoice with own|par
   · change A.raw.key (A.raw.rowFor p z); rw [own]; exact kp
   · change A.raw.key (A.raw.rowFor p z); rw [par]; exact pr.2.1
 have nz:A.Near z r:=A.near_of_key_touch kr adj.2.2.1
 have hi:=A.raw.site_height_bound pc pz pe cz ze se
 change u≤A.raw.Ht r c ∧ A.raw.Ht r z<v ∧ v<p at hi
 have lc:=A.touch_live (A.raw_hit.mp adj.2.1)
 have larger:=A.intrinsic nz lc (A.raw.live adj.2.1).2.2 cz
 have uf:u<f:=by have bet:=hi.1; rw [A.raw_height] at bet; dsimp only [f]; omega
 have fv:f<v:=by have bet:=hi.2.1; rw [A.raw_height] at bet; have:=(A.latest_bounds z r).2; dsimp only [f]; omega
 have br:A.birth r<f:=by
   have inside: A.raw.birth p<u:=(A.raw.live pc.2.1).2.1
   rcases rchoice with own|par
   · change r=p at own; rw [own]; change A.birth p<u at inside; omega
   · change r=A.raw.parent p at par; rw [par]
     have older:=A.raw.antitone kp pr.2.1 pr.1
     change A.birth (A.raw.parent p)<A.birth p at older
     change A.birth p<u at inside; omega
 exact ⟨rchoice,nz,(A.qualifying_far nz br).1,uf,fv,hi.2.2,br⟩

/-- Certificate used for the two-row physical-slab charge. The selected
target's preceding real FAR was after the p,c cohit, before the p,e cohit,
and it has the same date on the two delivered near scans. -/
theorem two_row_witness {p c z e u v} (pc:A.raw.AdjAt u p c) (pz:A.raw.Adj p z) (pe:A.raw.AdjAt v p e)
 (cz:c<z) (ze:z<e) (sc:A.raw.kind p c=A.raw.kind p z) (se:A.raw.kind p z=A.raw.kind p e)
 (consecutive:∀w,c<w→w<z→¬A.raw.Adj p w) (rz:A.stackParent c<z) :
 ∃r s f,(r=p ∨ r=A.stackParent p) ∧ (s=c ∨ s=A.stackParent c) ∧
   A.Near z r ∧ A.Near z s ∧ A.Far z f ∧ A.latestFar z r=f ∧ A.latestFar z s=f ∧
   u<f ∧ f<v ∧ v<p ∧ A.birth r<f ∧ A.birth s<f := by
 let r:=A.raw.rowFor p z
 let f:=A.latestFar z r
 obtain ⟨rchoice,nz,far,uf,fv,vp,br⟩:=A.site_contact pc pz pe cz ze sc se consecutive
 have adj:A.raw.AdjAt r c z:=A.raw.delivered ⟨u,pc⟩ pz cz sc consecutive
 have ends:=A.raw.same_kind_info pz ⟨v,pe⟩ ze se
 have eHit:=A.raw.delivered_hit ⟨v,pe⟩ ends.2.1
 rw [← ends.2.2.2] at eHit
 have he:A.raw.Hit r e:=eHit
 have kc:=(A.raw.live pc.2.2.1).1
 have kz:=(A.raw.live adj.2.2.1).1
 change u<f at uf
 obtain ⟨s,schoice,ks,sz,rs,none⟩:=A.raw.next_return adj he ze rz
 have nzs:A.Near z s:=A.near_of_key_touch ks sz
 have fixed:=A.latest_unchanged rs nz none
 have bs:A.birth s<f:=by
   have start:A.birth c<u:=(A.raw.live pc.2.2.1).2.1
   rcases schoice with own|par
   · rw [own]; omega
   · rw [par]
     have parC:=A.raw.parentInfo kc kz cz
     have older:=A.raw.antitone kc parC.2.1 parC.1
     change A.birth (A.raw.parent c)<A.birth c at older
     omega
 exact ⟨r,s,f,rchoice,schoice,nz,nzs,far,rfl,fixed,uf,fv,vp,br,bs⟩

end DequeUnder.Arm
