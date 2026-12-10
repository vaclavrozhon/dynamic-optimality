import Audits.OscillatorFamily
import Audits.TraversalPattern

/-! Reflecting the column index turns the southeast corner into a
southwest corner. Ordinary diagonal copies then preserve the reflected
rule, giving the uniform rectangular bootstrap its extremal family. -/
namespace DequeTraversalCorner
open DequeMatrix DequeOscMatrix

def flipCols (m : Matrix) (c : Nat) : Matrix := fun i j=>m i (c-1-j)

private theorem flip_mass (m : Matrix) (r c : Nat) :
    mass (flipCols m c) r c=mass m r c := by
  have rev : (List.range c).map (fun i=>c-1-i)=(List.range c).reverse := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp
  apply sum_eq_on; intro i hi
  let f : Nat→Nat:=fun j=>if m i j then 1 else 0
  change sum c (fun j=>f (c-1-j))=sum c f
  rw [←range_sum,←range_sum]
  rw [←show List.map f (List.map (fun j=>c-1-j) (List.range c))=
    List.map (fun j=>f (c-1-j)) (List.range c) by simp [List.map_map,Function.comp_def]]
  rw [rev,List.map_reverse]
  simp

private def reflectMark {m : Matrix} {r c : Nat} (e : Mark (flipCols m c) r c) :
    Mark m r c := ⟨e.row,c-1-e.col,e.rowBound,by have :=e.colBound;omega,e.hit⟩

private def unreflectMark {m : Matrix} {r c : Nat} (e : Mark m r c) :
    Mark (flipCols m c) r c := by
  have eq : c-1-(c-1-e.col)=e.col := by have :=e.colBound;omega
  exact ⟨e.row,c-1-e.col,e.rowBound,by have :=e.colBound;omega,by simpa [flipCols,eq] using e.hit⟩

private theorem local_map {α β : Type} {r c : α→Nat} {s t : β→Nat} (G : CornerPattern r c)
    (f : α→β)
    (rows : ∀x∈G.corner::G.sites,∀y∈G.corner::G.sites,r x<r y→s (f x)<s (f y))
    (cols : ∀x∈G.corner::G.sites,∀y∈G.corner::G.sites,c x<c y→t (f x)<t (f y)) :
    ∃H : CornerPattern s t,H.pairs.length=G.pairs.length := by
  have p0 : G.guard∈G.corner::G.sites := by simp [CornerPattern.sites]
  have p1 : G.center∈G.corner::G.sites := by simp [CornerPattern.sites]
  have p2 : G.afterCenter∈G.corner::G.sites := by simp [CornerPattern.sites]
  have p3 : G.corner∈G.corner::G.sites := by simp
  have side (a) (h:a∈G.pairs) : a.1∈G.corner::G.sites ∧ a.2∈G.corner::G.sites :=
    ⟨List.mem_cons_of_mem _ (G.side_sites h).1,List.mem_cons_of_mem _ (G.side_sites h).2⟩
  let H : CornerPattern s t := {
    guard:=f G.guard, center:=f G.center, afterCenter:=f G.afterCenter, corner:=f G.corner
    pairs:=G.pairs.map (fun a=>(f a.1,f a.2))
    first:=rows _ p0 _ p1 G.first
    centerRows:=rows _ p1 _ p2 G.centerRows
    capColumns:=⟨cols _ p1 _ p2 G.capColumns.1,cols _ p2 _ p0 G.capColumns.2⟩
    cornerCol:=cols _ p0 _ p3 G.cornerCol
    afterMiddle:=rows _ p2 _ p3 G.afterMiddle
    afterSides:=by
      intro b hb;obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hb
      exact rows _ (side a ha).2 _ p3 (G.afterSides a ha)
    sideRows:=by
      intro b hb;obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hb
      obtain ⟨l,m,h⟩:=G.sideRows a ha
      exact ⟨rows _ p0 _ (side a ha).1 l,rows _ (side a ha).1 _ p1 m,rows _ p2 _ (side a ha).2 h⟩
    sideColumns:=by
      intro b hb;obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hb
      obtain ⟨l,m⟩:=G.sideColumns a ha
      exact ⟨cols _ (side a ha).1 _ (side a ha).2 l,cols _ (side a ha).2 _ p1 m⟩
    separated:=List.pairwise_map.mpr (G.separated.imp_of_mem (fun ha hb lt=>
      cols _ (side _ ha).2 _ (side _ hb).1 lt)) }
  exact ⟨H,by simp [H]⟩

private theorem flipped_copies {k r c : Nat} {m : Matrix} (ok : AvoidsCorner k (flipCols m c) r c)
    (t : Nat) : AvoidsCorner k (flipCols (diagonal m r c) (t*c)) (t*r) (t*c) := by
  intro G size
  let E:=Mark (flipCols (diagonal m r c) (t*c)) (t*r) (t*c)
  have rp : 0<r := by have :=G.guard.rowBound;by_cases z:r=0 <;> simp_all <;> omega
  have cp : 0<c := by have :=G.guard.colBound;by_cases z:c=0 <;> simp_all <;> omega
  let actual (e : E):=t*c-1-e.col
  have equal (e : E) : e.row/r=actual e/c :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp e.hit).1
  have block (e : E) (h:e∈G.corner::G.sites) : e.row/r=G.corner.row/r := by
    rcases List.mem_cons.mp h with h|h
    · subst e;rfl
    · obtain ⟨_,small,left⟩:=G.sites_range h
      have high:=G.cornerCol
      have endC:=G.corner.colBound
      have rev : actual G.corner≤actual e := by dsimp [actual];omega
      have a:=Nat.div_le_div_right (c:=c) rev
      rw [←equal G.corner,←equal e] at a
      exact Nat.le_antisymm (Nat.div_le_div_right (c:=r) (Nat.le_of_lt small)) a
  let f (e : E) : Mark (flipCols m c) r c :=
    unreflectMark ⟨e.row%r,actual e%c,Nat.mod_lt _ rp,Nat.mod_lt _ cp,(Bool.and_eq_true_iff.mp e.hit).2⟩
  obtain ⟨H,length⟩:=local_map (s:=fun z : Mark (flipCols m c) r c=>z.row) (t:=fun z=>z.col) G f
    (by
      intro x hx y hy lt
      have eq:=(block _ hx).trans (block _ hy).symm
      have a:=Nat.div_add_mod x.row r
      have b:=Nat.div_add_mod y.row r
      rw [eq] at a
      change x.row%r<y.row%r;omega)
    (by
      intro x hx y hy lt
      have eq:=(block _ hx).trans (block _ hy).symm
      rw [equal x,equal y] at eq
      have a:=Nat.div_add_mod (actual x) c
      have b:=Nat.div_add_mod (actual y) c
      rw [eq] at a
      have upper:=y.colBound
      have ord : actual y<actual x := by dsimp [actual];omega
      have localOrder : actual y%c<actual x%c := by omega
      have xb:=Nat.mod_lt (actual x) cp
      have yb:=Nat.mod_lt (actual y) cp
      change c-1-(actual x%c)<c-1-(actual y%c);omega)
  exact ok H (length.trans size)

def cornerRule (k : Nat) : OrderedRule where
  allows:=fun m r c=>AvoidsCorner k (flipCols m c) r c
  zero:=by intro r c G; have h:=G.guard.hit; contradiction
  pull:=by
    intro m a r c s t ok f row col
    let g (e : Mark (flipCols a t) s t) :=unreflectMark (f (reflectMark e))
    apply reflects_corner ok g
    · intro u v lt;exact row _ _ lt
    · intro u v lt
      have b:=v.colBound
      have inv : (reflectMark v).col<(reflectMark u).col := by change t-1-v.col<t-1-u.col;omega
      have backward:=col _ _ inv
      have bound:=(f (reflectMark u)).colBound
      change c-1-(f (reflectMark u)).col<c-1-(f (reflectMark v)).col
      omega
  copies:=fun ok t=>flipped_copies ok t

theorem physical_flip {k r c : Nat} {m : Matrix} (ok : AvoidsCorner k m r c) :
    (cornerRule k).allows (flipCols m c) r c := by
  change AvoidsCorner k (flipCols (flipCols m c) c) r c
  let f (e : Mark (flipCols (flipCols m c) c) r c) : Mark m r c :=
    ⟨e.row,e.col,e.rowBound,e.colBound,by
      have eq : c-1-(c-1-e.col)=e.col := by have :=e.colBound;omega
      simpa [flipCols,eq] using e.hit⟩
  exact reflects_corner ok f (fun _ _ lt=>lt) (fun _ _ lt=>lt)

theorem flip_mass_eq (m : Matrix) (r c : Nat) : mass (flipCols m c) r c=mass m r c :=
  flip_mass m r c

end DequeTraversalCorner
