import SplayTraversal.DateHotGroups
import SplayTraversal.DateShortArm
import SplayTraversal.DateParity

/-! A separate direction on one high timestamp buys an additional record.
Only the actual terminal double can spend an extra low-group unit. -/
namespace SplayTraversal.Physical.Date.Counting
open Gap.BlockWords

def hotSites (xs : List Cell) (h0 : Int) : Finset Cell :=
  (xs.filter (fun c=>decide (h0<c.1))).toFinset

def terminal_shape (xs : List Cell) (h0 : Int) : Prop :=
  ∀pre tail,xs=pre++tail → (∀c∈tail,c.1=h0) → ShortArm (tail.map Prod.snd)

def deepBonus (xs : List Cell) := deepFee (xs.map Prod.snd)

private theorem hot_cut (xs : List Cell) (v : Int) (order : xs.Pairwise (fun a b=>b.1≤a.1))
    (floor : ∀x∈xs,v≤x.1) :
    ∃hi lo,xs=hi++lo ∧ (∀x∈hi,v<x.1) ∧ (∀x∈lo,x.1=v) := by
  induction xs with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons x xs ih =>
    have upper:=List.pairwise_cons.mp order
    have under:=floor x (.head _)
    by_cases eq:x.1=v
    · refine ⟨[],x::xs,rfl,by simp,?_⟩
      intro y m
      rcases List.mem_cons.mp m with rfl|lm
      · exact eq
      · have lo:=floor y (.tail _ lm);have hi:=upper.1 y lm;omega
    · obtain ⟨hi,lo,e,g,k⟩:=ih upper.2 (fun y ym=>floor y (.tail _ ym))
      refine ⟨x::hi,lo,congrArg (List.cons x) e,?_,k⟩
      intro y m; rcases List.mem_cons.mp m with rfl|hm
      · omega
      · exact g y hm

private theorem hot_eq {hi lo : List Cell} {v : Int} (h : ∀x∈hi,v<x.1) (l : ∀x∈lo,x.1=v) :
    hotSites (hi++lo) v=hi.toFinset := by
  apply Finset.ext;intro c
  simp only [hotSites,List.mem_toFinset,List.mem_filter,List.mem_append,decide_eq_true_eq]
  constructor
  · rintro ⟨m,p⟩;rcases m with e|e;exact e
    have eq:=l c e;omega
  · exact fun m=>⟨.inl m,h c m⟩

private theorem all_dates {hi lo : List Cell} {v : Int} (l : ∀x∈lo,x.1=v) :
    (insert v (dateSet (hi++lo))).card ≤ (dateSet hi).card+1 := by
  have sub : insert v (dateSet (hi++lo)) ⊆ insert v (dateSet hi) := by
    intro y m
    rcases Finset.mem_insert.mp m with rfl|pick
    · simp
    · obtain ⟨c,cm,eq⟩:=List.mem_map.mp (List.mem_toFinset.mp pick)
      rcases List.mem_append.mp cm with first|last
      · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨c,first,eq⟩))
      · exact Finset.mem_insert.mpr (.inl (eq.symm.trans (l c last)))
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)

theorem hot_matching (xs : List Cell) (v : Int) (order : xs.Pairwise (fun a b=>b.1≤a.1))
    (floor : ∀x∈xs,v≤x.1) (groups : EveryPlateau xs) (last : terminal_shape xs v) :
    2*fees (xs.map Prod.snd).reverse+xs.length%2+2*(insert v (dateSet xs)).card ≤
      4*(1+(hotSites xs v).card)+2*deepBonus xs := by
  obtain ⟨hi,lo,cut,high,low⟩:=hot_cut xs v order floor
  have short:=last hi lo cut low
  have nonfull:=all_dates (hi:=hi) low
  have work: (hotSites xs v).card=hi.toFinset.card:=by rw [cut,hot_eq high low]
  change _≤4*(1+(hotSites xs v).card)+2*deepFee (xs.map Prod.snd)
  rw [work]
  rw [←cut] at nonfull
  have raw:Pick (xs.map Prod.snd) (fees (xs.map Prod.snd).reverse):=by
    simpa using (actual (xs.map Prod.snd).reverse).rev
  by_cases zero:hi=[]
  · have e:xs=lo:=by simpa [zero] using cut
    have arm:ShortArm (xs.map Prod.snd):=e ▸ short
    have lowcount: (insert v (dateSet xs)).card≤1:=by simpa [zero,dateSet] using nonfull
    by_cases even : xs.length%2=0
    · have paid:=short_fee arm raw
      simp only [zero,List.toFinset_nil,Finset.card_empty] at *
      omega
    · have odd : xs.length%2=1:=by omega
      have sub:=Date.odd_disjoint (xs.map Prod.snd) (by simpa using odd)
      cases ex:xs.map Prod.snd with
      | nil => have len:=congrArg List.length ex;simp_all
      | cons a w =>
        rw [ex] at arm sub
        have pay:=short_spent arm sub
        simp only [zero,List.toFinset_nil,Finset.card_empty] at *
        omega
  · have ort:hi.Pairwise (fun a b=>b.1≤a.1):=by rw [cut] at order;exact (List.pairwise_append.mp order).1
    have valid:EveryPlateau hi:=by
      intro u w z d e t
      apply groups u w (z++lo) d _ t
      rw [cut,e];simp [List.append_assoc]
    have e : xs.map Prod.snd = hi.map Prod.snd++lo.map Prod.snd:=by rw [cut,List.map_append]
    have joined : Pick ((hi.map Prod.snd)++(lo.map Prod.snd)) (fees (xs.map Prod.snd).reverse) := by rw [←e];exact raw
    obtain ⟨i,p,rel⟩:=split_pair (hi.map Prod.snd) (lo.map Prod.snd) joined
    have hiPay:=high_groups hi ort valid p
    simp only [zero,ite_false] at hiPay
    have bonus:=deepFee_append (hi.map Prod.snd) (lo.map Prod.snd)
    rw [←e] at bonus
    rcases rel with ⟨j,lp,add⟩|⟨a,tail,j,ed,lp,add⟩
    · have lpBound:=short_fee short lp;omega
    · have sh:ShortArm (a::tail):=ed ▸ short
      have lpBound:=short_spent sh lp
      rw [←ed] at lpBound;omega

#print axioms hot_matching
end SplayTraversal.Physical.Date.Counting
