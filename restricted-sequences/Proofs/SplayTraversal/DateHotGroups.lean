import SplayTraversal.DateTurns

/-! A homogeneous high date buys two units with one observed direction,
or six units when both directions occur. -/
namespace SplayTraversal.Physical.Date.Counting
open Gap.BlockWords

private theorem nonempty_group {x : Cell} {pre : List Cell} {i}
    (arm : Armored ((x::pre).map Prod.snd)) (p : Pick ((x::pre).map Prod.snd) i) :
    i+2≤2*(x::pre).toFinset.card := by
  have one : 0<(x::pre).toFinset.card := Finset.card_pos.2 ⟨x,by simp⟩
  have two := armor_bound arm p
  by_cases big:2≤(x::pre).toFinset.card
  · omega
  have uniq:=Finset.card_le_one.mp (by omega : (x::pre).toFinset.card≤1)
  have no : (!x.2) ∉ (x::pre).map Prod.snd := by
    intro h
    obtain ⟨y,m,eq⟩:=List.mem_map.mp h
    have same:=uniq (a:=y) (by simpa using m) (b:=x) (by simp)
    rw [same] at eq;cases z:x.2 <;> simp [z] at eq
  have small:=p.boundCount (!x.2)
  rw [List.count_eq_zero.mpr no] at small
  omega

private theorem block_dates {x xs} (r : FirstBlock x xs) :
    dateSet (x::xs) = insert x.1 (dateSet r.post) := by
  ext y
  change y∈(List.map Prod.fst (x::xs)).toFinset ↔ _
  rw [List.mem_toFinset, Finset.mem_insert, List.mem_map]
  constructor
  · rintro ⟨c,mc,eq⟩
    rcases List.mem_cons.mp mc with rfl|hm
    · exact Or.inl eq.symm
    · rw [r.split] at hm
      rcases List.mem_append.mp hm with a|b
      · exact .inl (eq.symm.trans (r.same _ a))
      · exact .inr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨c,b,eq⟩))
  · rintro (rfl|m)
    · exact ⟨x,.head _,rfl⟩
    · obtain ⟨c,m,e⟩:=List.mem_map.mp (List.mem_toFinset.mp m)
      exact ⟨c,.tail _ (by rw [r.split]; exact List.mem_append_right _ m),e⟩

private theorem block_sites {x xs} (r : FirstBlock x xs) :
    (x::xs).toFinset.card=(x::r.pre).toFinset.card+r.post.toFinset.card := by
  have e:(x::xs)=(x::r.pre)++r.post:=congrArg (List.cons x) r.split
  have dis : Disjoint (x::r.pre).toFinset r.post.toFinset := by
    apply Finset.disjoint_left.mpr
    intro y hm lm
    have low:=r.lower y (List.mem_toFinset.mp lm)
    rcases List.mem_cons.mp (List.mem_toFinset.mp hm) with rfl|m
    · omega
    · have same:=r.same y m;omega
  calc
    _ = (((x::r.pre)++r.post).toFinset).card := congrArg (fun t : List Cell => t.toFinset.card) e
    _ = _ := by rw [List.toFinset_append,Finset.card_union_of_disjoint dis]

/-- Counting the joins against both-direction groups leaves one boundary
unit free at the shallow end of any nonempty high prefix. -/
theorem high_groups (xs : List Cell) (desc : xs.Pairwise (fun a b=>b.1≤a.1))
    (sh : EveryPlateau xs) {n} (p : Pick (xs.map Prod.snd) n) :
    n+(if xs=[] then 0 else 1)+(dateSet xs).card ≤ 2*xs.toFinset.card := by
  match xs with
  | [] => cases p;simp [dateSet]
  | x::xs =>
    obtain ⟨le,rd⟩:=List.pairwise_cons.mp desc
    obtain ⟨r⟩:=firstBlock xs rd le
    have e:(x::xs)=(x::r.pre)++r.post:=congrArg (List.cons x) r.split
    have all:Pick (((x::r.pre).map Prod.snd)++r.post.map Prod.snd) n:=by
      rw [←List.map_append,←e];exact p
    have date_upper:(dateSet (x::xs)).card≤(dateSet r.post).card+1 :=by
      rw [block_dates r];exact Finset.card_insert_le _ _
    have sizes:=block_sites r
    simp only [List.cons_ne_nil,ite_false]
    by_cases ze:r.post=[]
    · have eq:x::xs=x::r.pre:=by simpa only [ze,List.append_nil] using e
      have bound:=nonempty_group (r.arm sh) (eq ▸ p)
      have dz:(dateSet r.post).card=0:=by simp [ze,dateSet]
      rw [dz] at date_upper
      omega
    · obtain ⟨i,j,p1,p2,mixed⟩:=Pick.cut _ _ all
      have first:=nonempty_group (r.arm sh) p1
      have rest:=high_groups r.post (r.sorted rd) (r.suffix sh) p2
      simp only [ze,ite_false] at rest
      omega
termination_by xs.length
decreasing_by
  have e:=congrArg List.length r.split
  simp only [List.length_append] at e
  simp only [List.length_cons]
  omega

#print axioms high_groups
end SplayTraversal.Physical.Date.Counting
