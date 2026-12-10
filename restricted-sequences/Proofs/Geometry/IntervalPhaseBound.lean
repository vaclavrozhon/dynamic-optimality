import Geometry.IntervalPhasePlan

namespace DequeSplit.IntervalPhases
open DequeHeights DequePathSearch DequeSplit.Mixed
noncomputable section

private theorem sum_sizes (cs:Blocks) : (sizes cs).sum=cs.flatten.length := by simp [sizes]

theorem Plan.tariff {C a b r w} (p:Plan C a b r w) (S:Layout) (t:Int)
    (ls:sizes S.left=a) (ps:S.past.flatten.length=b) (rs:sizes S.right=r)
    (g:S.good) (old:Below t S.array) :
    searchCost t S.array w ≤
      (C+2)*(a.sum+r.sum)+4*(a.length+r.length)+8*w.length+S.credit := by
  induction p generalizing S t with
  | stop => simp [searchCost]
  | @mirror a r w b opposite ih =>
    have other:=ih S.face t rs (by simpa [Layout.face] using ps) ls (S.good_face g) (by
      simpa [Below] using old)
    have n:S.face.array.length=a.sum+b+r.sum:=by
      rw [Layout.array_face,List.length_reverse]
      simp only [Layout.array,List.length_append,List.length_reverse,←sum_sizes,ls,rs]
      rw [sum_sizes,ps]
    have rot:=cost_flip t S.face.array w (fun j m=>by have :=opposite.valid j m;omega)
    rw [n,Layout.array_face,List.reverse_reverse] at rot
    rw [rot]
    simp only [Layout.array_face,Layout.credit_face,List.length_map] at other ⊢
    rw [Nat.add_comm r.sum a.sum] at other
    omega
  | @right a r w u b n legal within tail ih =>
    obtain ⟨L,B,Z⟩:=S
    cases Z with
    | nil => simp [sizes] at rs
    | cons D R =>
      change sizes (D::R)=n::r at rs
      have width:D.length=n:=List.cons.inj rs |>.1
      have dims:sizes R=r:=List.cons.inj rs |>.2
      change sizes L=a at ls
      change B.flatten.length=b at ps
      let S:Layout:=⟨L,B,D::R⟩
      let F:Frame:=⟨L,B,D,R⟩
      have pre:F.prefixSize=a.sum+b:=by
        change L.flatten.length+B.flatten.length=a.sum+b
        rw [←sum_sizes,ls,ps]
      have full:F.array=S.array:=by simp [F,S,Frame.array,Layout.array,List.append_assoc]
      have fgood:F.good:=⟨g.1,g.2.1,fun v vm=>g.2.2 v (List.mem_cons_of_mem D vm)⟩
      have fold:Below t F.array:=full.symm ▸ old
      have active:Below t D:=fun z zm=>fold z (by simp [F,Frame.array,zm])
      obtain ⟨Y,yg,yl,yp,yr,ya,yf,localFee⟩:=F.run t w
        (fun j jm=>by change j<D.length;rw [width];exact legal j jm) fgood fold
      let U:Layout:=⟨Y.left,Y.past++[Y.active],Y.right⟩
      have udim:Y.active.length=n:=by
        rw [ya]; exact ((advance_info t D w active).1).trans width
      have ypast:Y.past.flatten.length=b:=by
        rw [←sum_sizes,yp,sum_sizes];exact ps
      have stable:U.array=Y.array:=by simp [U,Layout.array,Frame.array,List.append_assoc]
      have ugood:U.good:=by
        refine ⟨yg.1,?_,yg.2.2⟩
        intro v mem
        rcases List.mem_append.mp mem with m|q
        · exact yg.2.1 v m
        · have e:v=Y.active:=List.mem_singleton.mp q
          rw [e,ya];intro emp
          have bad:=congrArg List.length emp
          rw [(advance_info t D w active).1] at bad
          exact g.2.2 D List.mem_cons_self (List.length_eq_zero_iff.mp bad)
      have clock:Below (t+w.length) U.array:=by
        rw [stable,yf];simpa only [List.length_map] using (advance_info t F.array (w.map (F.prefixSize+·)) fold).2
      have next:=ih U (t+w.length) (yl.trans ls) (by
        change (Y.past++[Y.active]).flatten.length=b+n
        simp [ypast,udim]) (yr.trans dims) ugood clock
      have beginFee:F.credit ≤ S.credit:=by
        have d:=waiting_tail D R
        simp only [F,S,Frame.credit,Layout.credit];omega
      have endFee:U.credit ≤ Y.credit+2*n+4:=by
        have pay:=served_snoc Y.past Y.active
        simp only [U,Layout.credit,Frame.credit,udim] at pay ⊢
        omega
      have internal:=within t D width active
      change searchCost t D w ≤ C*n at internal
      change searchCost t F.array (w.map (F.prefixSize+·))+Y.credit ≤
        searchCost t D w+F.credit+8*w.length at localFee
      rw [full,pre] at yf localFee
      rw [stable,yf] at next
      change searchCost t S.array (w.map (a.sum+b+·)++u) ≤ _
      rw [price_append]
      simp only [List.sum_cons,List.length_cons,List.length_append,List.length_map] at next ⊢
      change _≤_ + S.credit
      have decompose:(C+2)*(a.sum+(n+r.sum))=(C+2)*(a.sum+r.sum)+C*n+2*n:=by ring
      omega

/-- No block has been served at a genuine initial cut. Each phase word
may recur to its own ranks in any order satisfying its local price bound. -/
theorem Plan.cost {C w} (L R:Blocks) (t:Int) (p:Plan C (sizes L) 0 (sizes R) w)
    (l:Proper L) (r:Proper R) (old:Below t (L.flatten.reverse++R.flatten)) :
    searchCost t (L.flatten.reverse++R.flatten) w ≤
      (C+4)*(L.flatten.length+R.flatten.length)+6*(L.length+R.length)+8*w.length := by
  let S:Layout:=⟨L,[],R⟩
  have main:=p.tariff S t rfl rfl rfl ⟨l,fun _ m=>by contradiction,r⟩ (by simpa [S,Layout.array] using old)
  have a:=waiting_initial L
  have b:=waiting_initial R
  have zero:served []=0:=by simp [served,bank,tops,DequeBlocks.potential,DequeBlocks.left_nil]
  simp only [S,Layout.array,Layout.credit,List.flatten_nil,List.append_nil,
    zero,add_zero] at main
  rw [sum_sizes,sum_sizes] at main
  have names (X:Blocks):(sizes X).length=X.length:=by simp [sizes]
  rw [names,names] at main
  have identity:(C+4)*(L.flatten.length+R.flatten.length)=
      (C+2)*(L.flatten.length+R.flatten.length)+2*L.flatten.length+2*R.flatten.length:=by ring
  omega

end
end DequeSplit.IntervalPhases
#print axioms DequeSplit.IntervalPhases.Plan.cost
