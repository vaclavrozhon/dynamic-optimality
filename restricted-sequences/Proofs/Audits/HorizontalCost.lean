import Audits.HorizontalBands
import Audits.HorizontalLift
import Audits.HorizontalTall

namespace DequeHorizontal
open DequeMatrix DequeOscMatrix

def Tall (xs : List Pixel) : Prop := ∀r : Fin 5,r∈xs.map Prod.fst

noncomputable def denseFlag {m : Matrix} {i n : Nat} (a : Piece m i n) : Bool := @decide (¬Thin a.cells) (Classical.propDecidable _)
noncomputable def tallFlag {m : Matrix} {i n : Nat} (a : Piece m i n) : Bool := @decide (Tall a.cells) (Classical.propDecidable _)

noncomputable def endMatrix (m : Matrix) (n : Nat) : Matrix :=
  fun i j=>decide (j∈(band m i n).parts.map Piece.hi)

noncomputable def denseMatrix (m : Matrix) (n : Nat) : Matrix := by
  classical
  exact fun i j=>decide (∃a∈(band m i n).parts,a.hi=j ∧ ¬Thin a.cells)

theorem end_avoids {m : Matrix} {k n : Nat} (ok : AvoidDouble k m (5*n) (5*n)) :
    AvoidDouble k (endMatrix m n) n n := by
  apply starts_avoid ok
  · intro i hi j hj e
    obtain ⟨a,mem,eq⟩:=List.mem_map.mp (of_decide_eq_true e)
    obtain ⟨z,zm,lower⟩:=a.endpoint
    obtain ⟨_,upper⟩:=a.inside z zm
    refine ⟨z.1,z.1.isLt,z.2-5*j,by omega,?_⟩
    have adjust : 5*j+(z.2-5*j)=z.2 := by omega
    rw [adjust];exact a.actual z zm
  · intro i hi j hj l hl lt x y
    obtain ⟨a,am,ae⟩:=List.mem_map.mp (of_decide_eq_true x)
    obtain ⟨b,bm,be⟩:=List.mem_map.mp (of_decide_eq_true y)
    let g:=band m i n
    have index (u) (um : u∈g.parts) : ∃h,∃hh:h<g.parts.length,g.parts[h]=u := by
      exact List.mem_iff_getElem.mp um
    obtain ⟨ai,ab,ar⟩:=index a am
    obtain ⟨bi,bb,br⟩:=index b bm
    have order : ai<bi := by
      by_cases same : ai=bi
      · subst bi
        have e : a=b := ar.symm.trans br
        have samecol : j=l := ae.symm.trans ((congrArg Piece.hi e).trans be)
        omega
      · apply Nat.lt_of_not_ge
        intro rev
        have h:=g.ordered.rel_getElem_of_lt bb ab (show bi<ai by omega)
        rw [br,ar] at h
        change b.hi<a.lo at h
        have av:=a.ordered;omega
    have pair:=g.pairs.rel_getElem_of_lt ab bb order
    rw [ar,br,ae,be] at pair
    obtain ⟨u,v,w,r⟩:=pair
    exact ⟨u,u.isLt,v,w,r⟩

theorem dense_base {m : Matrix} {k n : Nat} (ok : AvoidDouble k m (5*n) (5*n)) :
    Avoids k (denseMatrix m n) n n := by
  classical
  apply dense_avoids ok
  intro i hi j hj e
  obtain ⟨a,mem,eq,bad⟩ := of_decide_eq_true e
  obtain ⟨narrow,_⟩:=a.shape.resolve_left bad
  obtain ⟨u,um,v,vm,rows,ord⟩:=row_clash a.distinct bad
  have h:=a.inside u um;have d:=a.inside v vm
  have ea : 5*j+(u.2-5*j)=u.2 := by omega
  have eb : 5*j+(v.2-5*j)=v.2 := by omega
  refine ⟨u.1,u.1.isLt,u.2-5*j,by omega,v.2-5*j,by omega,by omega,?_,?_⟩
  · rw [ea];exact a.actual u um
  · rw [eb,rows];exact a.actual v vm

private theorem thin_length {xs : List Pixel} (thin : Thin xs) : xs.length ≤ 5 := by
  have sub : xs.map Prod.fst ⊆ List.finRange 5 := fun _ _=>List.mem_finRange _
  simpa using thin.length_le_of_subset sub

private theorem short_length {xs : List Pixel} (thin : Thin xs) (short : ¬Tall xs) : xs.length ≤ 4 := by
  classical
  obtain ⟨r,rh⟩:=Classical.not_forall.mp short
  have sub : xs.map Prod.fst ⊆ (List.finRange 5).filter (fun v=>v != r) := by
    intro q h
    have e : q≠r := by intro eq;subst q;exact rh h
    exact List.mem_filter.mpr ⟨List.mem_finRange _,by simp [e]⟩
  have cap : ∀r : Fin 5,((List.finRange 5).filter (fun v=>v != r)).length=4 := by decide
  simpa [cap] using thin.length_le_of_subset sub

private theorem tall_count {m : Matrix} {k n : Nat} (ok : AvoidDouble k m (5*n) (5*n))
    (i : Nat) (hi : i<n) :
    ((band m i n).parts.filter (tallFlag)).length≤2*k+3 := by
  classical
  let G:=band m i n
  let tall:=G.parts.filter (tallFlag)
  have witness (a : Piece m i n) (ha : Tall a.cells) (r : Fin 5) :
      ∃j, (r,j)∈a.cells := by
    obtain ⟨⟨x,j⟩,mem,eq⟩:=List.mem_map.mp (ha r)
    exact ⟨j,eq ▸ mem⟩
  let name (a : Piece m i n) (r : Fin 5) := if h:Tall a.cells then Classical.choose (witness a h r) else 0
  have inName (a : Piece m i n) (ha : Tall a.cells) (r : Fin 5) : (r,name a r)∈a.cells := by
    simp only [name,dif_pos ha]
    exact Classical.choose_spec (witness a ha r)
  have yes (p) (mem : p∈tall) : Tall p.cells := of_decide_eq_true (List.mem_filter.mp mem).2
  have all : tall.Pairwise Before := G.ordered.sublist List.filter_sublist
  have wo : (tall.map name).Pairwise (fun a b =>∀h h',a h<b h') := by
    apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro j l hj hl lt r s
    have ht:=all.rel_getElem_of_lt hj hl lt
    have pa:=(tall[j]).inside _ (inName _ (yes _ (List.getElem_mem hj)) r)
    have pb:=(tall[l]).inside _ (inName _ (yes _ (List.getElem_mem hl)) s)
    change (tall[j]).hi<(tall[l]).lo at ht
    change name tall[j] r<name tall[l] s
    simp only at pa pb
    omega
  have val:=tall_cap ok i hi (tall.map name) wo (by
    intro w mem r
    obtain ⟨a,am,rfl⟩:=List.mem_map.mp mem
    have actual:=inName a (yes a am) r
    have h:=(a.inside _ actual).2;have b:=a.bound
    exact ⟨by omega,a.actual _ actual⟩)
  simpa [tall,G] using val

private theorem price_parts {m : Matrix} {i n : Nat} (ps : List (Piece m i n)) :
    (ps.map (fun a=>a.cells.length)).sum≤4*ps.length+
      25*(ps.filter (denseFlag)).length+
      (ps.filter (tallFlag)).length := by
  classical
  induction ps with
  | nil => simp
  | cons a ps ih =>
    by_cases thin : Thin a.cells
    · by_cases tall : Tall a.cells
      · have b:=thin_length thin;simp only [List.map_cons,List.sum_cons,List.length_cons,List.filter_cons,denseFlag,tallFlag,thin,tall,not_true_eq_false,not_false_eq_true,decide_true,decide_false,Bool.false_eq_true,if_false,if_true,Nat.mul_succ] at ih ⊢;omega
      · have b:=short_length thin tall;simp only [List.map_cons,List.sum_cons,List.length_cons,List.filter_cons,denseFlag,tallFlag,thin,tall,not_true_eq_false,not_false_eq_true,decide_true,decide_false,Bool.false_eq_true,if_false,if_true,Nat.mul_succ] at ih ⊢;omega
    · have b:=(a.shape.resolve_left thin).2
      by_cases tall : Tall a.cells <;> simp only [List.map_cons,List.sum_cons,List.length_cons,List.filter_cons,denseFlag,tallFlag,thin,tall,not_true_eq_false,not_false_eq_true,decide_true,decide_false,Bool.false_eq_true,if_false,if_true,Nat.mul_succ] at ih ⊢ <;> omega

private theorem indicator_length (n : Nat) (p : Nat→Bool) :
    ((List.range n).filter p).length=sum n (fun j=>if p j then 1 else 0) := by
  induction n with
  | zero => rfl
  | succ n ih => cases h:p n <;> simp [List.range_succ,ih,h,sum]

private theorem bound_ends {m : Matrix} {i n : Nat} (ps : List (Piece m i n)) (ord : ps.Pairwise Before)
    (q : Matrix) (hit : ∀a∈ps,q i a.hi=true) : ps.length≤rowSum q i n := by
  have nd : (ps.map Piece.hi).Nodup := by
    apply List.pairwise_map.mpr
    apply ord.imp
    intro a b h
    have bd:=b.ordered;change a.hi<b.lo at h
    omega
  have sub : ps.map Piece.hi ⊆ (List.range n).filter (q i) := by
    intro j hj;obtain ⟨a,mem,rfl⟩:=List.mem_map.mp hj
    exact List.mem_filter.mpr ⟨List.mem_range.mpr a.bound,hit a mem⟩
  have pay:=nd.length_le_of_subset sub
  simpa [indicator_length,rowSum] using pay

theorem chunk_recurrence {m : Matrix} {k n : Nat} (ok : AvoidDouble k m (5*n) (5*n)) :
    mass m (5*n) (5*n)≤4*mass (endMatrix m n) n n+25*mass (denseMatrix m n) n n+n*(2*k+3) := by
  classical
  have per (i : Nat) (hi : i<n) :
      (((band m i n).parts).map (fun a=>a.cells.length)).sum≤
      4*rowSum (endMatrix m n) i n+25*rowSum (denseMatrix m n) i n+(2*k+3) := by
    let G:=band m i n
    have all:=bound_ends G.parts G.ordered (endMatrix m n) (by
      intro a am;apply decide_eq_true
      exact List.mem_map.mpr ⟨a,am,rfl⟩)
    let ds:=G.parts.filter (denseFlag)
    have d:=bound_ends ds (G.ordered.sublist List.filter_sublist) (denseMatrix m n) (by
      intro a am;apply decide_eq_true
      have h:=List.mem_filter.mp am
      exact ⟨a,h.1,rfl,@of_decide_eq_true _ (Classical.propDecidable _) h.2⟩)
    have t:=tall_count ok i hi
    have base:=price_parts G.parts
    change ds.length≤_ at d
    change G.parts.length≤_ at all
    change (G.parts.map (fun a=>a.cells.length)).sum≤4*G.parts.length+25*ds.length+_ at base
    change (G.parts.filter tallFlag).length≤2*k+3 at t
    change (G.parts.map (fun a=>a.cells.length)).sum≤_
    omega
  rw [partition_mass]
  have total:=sum_le_on per
  have collect (f g : Nat→Nat) (x n : Nat) :
      (sum n (fun i=>4*f i+25*g i+x))=4*sum n f+25*sum n g+n*x := by
    induction n with
    | zero => simp [sum]
    | succ n ih =>
      change sum n (fun i=>4*f i+25*g i+x)+(4*f n+25*g n+x)=4*(sum n f+f n)+25*(sum n g+g n)+(n+1)*x
      rw [ih,Nat.add_mul,Nat.one_mul];omega
  exact (collect _ _ _ _ ▸ total)

end DequeHorizontal
