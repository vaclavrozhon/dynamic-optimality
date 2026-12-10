import SplayTraversal.FringeColorSpan
import SplayTraversal.SparseSingleton

namespace SplayTraversal.Fringe
open DequeSplay DequeSplay.StaticPath DequeSplay.RightCompiler
open BinaryTree SplayTree SplayTraversal.Physical

theorem sparse_color_row {m lo hi : Nat} {T : BinaryTree Nat} (w : Fin m→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T)
    (distinct : Function.Injective w) (bounds : lo≤hi)
    (f : Nat→Nat) (mono : Monotone f) (U : Finset Nat) (i : Fin m) (out : w i<lo ∨ hi<w i)
    (future : ∀y∈rowHits T w i lo hi,InComponent w i y)
    (sample : ∀y∈rowHits T w i lo hi,y∈U) :
    (colors f (rowHits T w i lo hi)).card+colorReserve f U T w i.succ lo hi ≤
      colorReserve f U T w i.castSucc lo hi+15*positive T w i lo hi+2*(localReceipts T w i lo hi).card := by
  classical
  let t:=splaySeq T w i.castSucc
  let xs:=rowHits T w i lo hi
  have ordi:=seq_bst bst w i.castSucc
  have hasI:=seq_member (has i) w i.castSucc
  obtain ⟨q,pre,post,tags,names⟩:=scene_match t ordi hasI out bounds
  change contacts q=xs at names
  have uniq : (contacts q).Nodup := names ▸ hits_nodup ordi out bounds
  let G:=(singleKeys q).toFinset.filter (fun y=>markedAt T w i.castSucc lo hi y)
  have seenG : ∀y∈G,y∈xs := by
    intro y hy
    rw [←names]
    exact (single_sublist q).subset (List.mem_toFinset.mp (Finset.mem_filter.mp hy).1)
  have gCost:=active_marked_singles w bst has distinct i out G seenG
    (fun _ h=>future _ (seenG _ h)) (fun _ h=>(Finset.mem_filter.mp h).2)
    (fun _ h=>tags ▸ mem_singleKeys.mp (List.mem_toFinset.mp (Finset.mem_filter.mp h).1))
    (localReceipts T w i lo hi) (fun _ h hist=>Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (seenG _ h),hist⟩)
  have goodCost : G.card≤3*positive T w i lo hi+(localReceipts T w i lo hi).card := by
    by_cases empty:xs=[]
    · have none:G=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by intro y m; have seen:=seenG y m; simp [empty] at seen)
      simp [none]
    · simpa [positive,show rowHits T w i lo hi≠[] from empty] using gCost
  have subs : ∀y∈contacts q,y∈supportSurface U T w i.castSucc lo hi := by
    intro y hy; rw [names] at hy
    exact mem_supportSurface.mpr ⟨visit_surface t ordi out bounds hy,sample y hy⟩
  let D : ColorBudget f q := {
    pre := supportSurface U T w i.castSucc lo hi
    post := supportSurface U T w i.succ lo hi
    badPre := supportBad U T w i.castSucc lo hi
    badPost := supportBad U T w i.succ lo hi
    ends := endpointSet xs
    good := G
    packed := native_packed ordi bounds out f mono q names
    shrink := support_shrink w bst has bounds i out U
    growth := support_bad_growth w bst has bounds i out U f
    full := fun c _=>cell_size q f c uniq _ subs
    depleted := by
      intro c active inner
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨yB,fy⟩:=mem_fiber.mp hy
      obtain ⟨ss,no⟩:=mem_supportBad.mp yB
      exact no (middle_marked_next w bst has out bounds
        (outside_edges_middle mono (names ▸ active) inner fy) (mem_supportSurface.mp ss).1)
    survive := by
      intro c active inner
      have h:=cell_survivors ordi hasI bounds out f mono q U tags names active inner
      simpa only [supportSurface,splaySeq_succ] using h
    single_pay := by
      intro c _ none some
      obtain ⟨⟨y,r⟩,inCell,mode⟩:=List.countP_pos_iff.mp (show 0<singleCount (cell f q c) from Nat.pos_of_ne_zero some)
      have er:r=.single:=by simpa using mode
      subst r
      obtain ⟨atRow,fc⟩:=mem_colored.mp inCell
      have sk:=mem_singleKeys.mpr atRow
      have live:=subs y ((single_sublist q).subset sk)
      have good:markedAt T w i.castSucc lo hi y := by
        by_contra no
        have bad:y∈fiber f c (supportBad U T w i.castSucc lo hi):=mem_fiber.mpr ⟨mem_supportBad.mpr ⟨live,no⟩,fc⟩
        have empty:=Finset.card_eq_zero.mp none
        rw [empty] at bad
        simp at bad
      exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr sk,good⟩,fc⟩ }
  have cover : colors f (contacts q) ⊆ U.image f := by
    rintro c mem
    obtain ⟨y,seen,eq⟩:=Finset.mem_image.mp mem
    exact Finset.mem_image.mpr ⟨_,(mem_supportSurface.mp (subs y (List.mem_toFinset.mp seen))).2,eq⟩
  have total:=D.total _ cover
  have endCost : (endpointSet xs).card≤2*positive T w i lo hi := by
    have h:=endpoints_le xs
    have price : (if xs=[] then 0 else 2)=2*positive T w i lo hi := by
      change (if xs=[] then 0 else 2)=2*(if xs=[] then 0 else 1);split <;> rfl
    rwa [←price]
  change (colors f (contacts q)).card+colorReserve f U T w i.succ lo hi ≤
      colorReserve f U T w i.castSucc lo hi+2*((endpointSet xs).card+G.card+(endpointSet xs).card)+
        (if contacts q=[] then 0 else 1) at total
  rw [names] at total
  change _ ≤ _+_+positive T w i lo hi at total
  change (colors f xs).card+_≤_
  omega

theorem sparse_color_span {m lo hi : Nat} {T : BinaryTree Nat} (w : Fin m→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T)
    (distinct : Function.Injective w) (bounds : lo≤hi) (a b : Fin (m+1)) (period : a ≤ b)
    (out : ∀i∈during a b,w i<lo ∨ hi<w i)
    (future : ∀i∈during a b,∀y∈rowHits T w i lo hi,InComponent w i y)
    (f : Nat→Nat) (mono : Monotone f) (U : Finset Nat)
    (sample : ∀i∈during a b,∀y∈rowHits T w i lo hi,y∈U) (K : Nat) (kpos : 0<K) :
    K*(∑i∈during a b,(colors f (rowHits T w i lo hi)).card) ≤
      K*(15*(∑i∈during a b,positive T w i lo hi)+2*(∑i∈during a b,(localReceipts T w i lo hi).card))+
      4*U.card+4*K*(U.image f).card*(1+Nat.clog 2 K) := by
  have start:=scaled_reserve (lo:=lo) (hi:=hi) T w a f U K kpos
  have raw:=time_telescope (fun i=>(colors f (rowHits T w i lo hi)).card)
    (fun i=>15*positive T w i lo hi+2*(localReceipts T w i lo hi).card)
    (fun t=>colorReserve f U T w t lo hi) a b period
    (fun i mem=>by simpa only [Nat.add_assoc] using (sparse_color_row w bst has distinct bounds f mono U i (out i mem) (future i mem) (sample i mem)))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at raw
  have coarse : (∑i∈during a b,(colors f (rowHits T w i lo hi)).card)≤
      colorReserve f U T w a lo hi+(15*(∑i∈during a b,positive T w i lo hi)+2*(∑i∈during a b,(localReceipts T w i lo hi).card)) := by omega
  have scaled:=Nat.mul_le_mul_left K coarse
  rw [Nat.mul_add] at scaled
  omega

#print axioms sparse_color_span
end SplayTraversal.Fringe
