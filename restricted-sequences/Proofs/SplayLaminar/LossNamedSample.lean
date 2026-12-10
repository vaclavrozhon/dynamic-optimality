import SplayLaminar.LossSample

/-! A rectangular sample on groups of disjoint columns. Each target name
identifies its nominated site. All costs are integers. -/
namespace SplayLossSample
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable

theorem named_region {X W : Type*} [Fintype X] (visits : Finset W)
    (row col name : X → Nat) (parent : Nat → Nat) (stride : Nat)
    (time key : W → Nat) (bounded : ∀x, row x < stride)
    (determined : ∀ x y : X, row x=row y → col x=col y → x=y)
    (unique : Function.Injective name)
    (bracket : ∀ l r b : X, row l=row r → parent (col l)=parent (col b) →
      parent (col r)=parent (col b) → row l<row b → col l<col b → col b<col r →
      ∃w∈visits,time w=row l ∧ key w=name b)
    (q:Nat) (hq:0<q) :
    q*Fintype.card X ≤
      2*q*(univ.image (fun x => (parent (col x),row x))).card +
      q*q*(univ.image col).card + visits.card := by
  classical
  let code (x:X) := parent (col x)*stride+row x
  let enc (x:X) := (code x,col x)
  let cells := univ.image enc
  let fetch (p:Nat) (f:X→Nat) := if h : ∃x,name x=p then f h.choose else 0
  have fetch_m (x:X) (f:X→Nat) : fetch (name x) f=f x := by
    have h:∃v,name v=name x:=⟨x,rfl⟩
    simp only [fetch,dite_eq_left h,unique h.choose_spec]
  let frm (w:W) := fetch (key w) (fun x=>parent (col x)*stride+time w)
  let dest (w:W) := fetch (key w) code
  let tgt (w:W) := fetch (key w) col
  have recover (x y:X) (same:code x=code y) :
      parent (col x)=parent (col y) ∧ row x=row y := by
    have m := congrArg (· % stride) same
    simp only [code,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (bounded x),
      Nat.mod_eq_of_lt (bounded y)] at m
    have p : parent (col x)*stride=parent (col y)*stride := by
      change _*_+_= _*_+_ at same
      omega
    exact ⟨Nat.eq_of_mul_eq_mul_right (by have := bounded x; omega) p,m⟩
  have inj : Function.Injective enc := fun x y h =>
    determined x y (recover x y (congrArg Prod.fst h)).2 (congrArg Prod.snd h)
  have mem {a b : Nat} (h:(a,b)∈cells) : ∃x,code x=a ∧ col x=b := by
    obtain ⟨x,_,e⟩:=mem_image.mp h
    exact ⟨x,congrArg Prod.fst e,congrArg Prod.snd e⟩
  have raw := fixed_region_any cells visits frm dest tgt (by
    intro a b c l r al ac ar bc earlier lc cr
    obtain ⟨xL,Lr,Lc⟩:=mem al
    obtain ⟨xC,Cr,Cc⟩:=mem ac
    obtain ⟨xR,Rr,Rc⟩:=mem ar
    obtain ⟨xB,Br,Bc⟩:=mem bc
    obtain ⟨LD,LA⟩:=recover xL xC (Lr.trans Cr.symm)
    obtain ⟨RD,RA⟩:=recover xR xC (Rr.trans Cr.symm)
    have cb:=congrArg parent (Cc.trans Bc.symm)
    have lb : row xL<row xB := by
      have e:=Lr.trans_lt (lt_of_lt_of_eq earlier Br.symm)
      simpa only [code,LD.trans cb,Nat.add_lt_add_iff_left] using e
    obtain ⟨w,within,wr,wk⟩:=bracket xL xR xB (LA.trans RA.symm) (LD.trans cb)
      (RD.trans cb) lb (Lc.trans_lt (lt_of_lt_of_eq lc Bc.symm)) (Bc.trans_lt (lt_of_lt_of_eq cr Rc.symm))
    refine ⟨w,within,?_,?_,?_⟩
    · dsimp only [frm]
      rw [wk,fetch_m xB (fun x=>parent (col x)*stride+time w),wr,←LD.trans cb]
      exact Lr
    · simpa only [dest,wk,fetch_m xB code] using Br
    · simpa only [tgt,wk,fetch_m xB col] using Bc) q hq
  have colSet : cells.image Prod.snd=univ.image col := by
    simp [cells,enc,Finset.image_image,Function.comp_def]
  have rowSet : cells.image Prod.fst =
      (univ.image (fun x:X=>(parent (col x),row x))).image (fun p=>p.1*stride+p.2) := by
    simp [cells,enc,code,Finset.image_image,Function.comp_def]
  have number : cells.card=Fintype.card X := by
    rw [show cells=univ.image enc from rfl,card_image_of_injective _ inj,card_univ]
  rw [number,colSet,rowSet] at raw
  exact raw.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ card_image_le) _) _)

end
end SplayLossSample
