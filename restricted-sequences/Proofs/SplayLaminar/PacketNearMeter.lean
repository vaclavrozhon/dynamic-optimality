import SplayLaminar.PacketLossCensus
import SplayLaminar.GapSparseProcess

namespace SplayLaminar.Packet
open DequeSplay DequeSplay.Tree DequeSplay.Relaxed SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset
open GapProjection (Covers fineColor cut)
noncomputable section

def singleNames : NearMatch→Finset Nat
  | .source ..=>∅
  | .single a _ m=>insert a (singleNames m)
  | .pair _ _ _ _ m=>singleNames m

theorem mem_singleNames {y : Nat} (m:NearMatch) : y∈singleNames m ↔ (y,.single)∈ownTape m := by
  induction m <;> simp_all [singleNames,ownTape]

theorem roots_tape (m:NearMatch) :
    ends m=insert m.sourceName (ownTape m).unzip.1.toFinset := by
  induction m with
  | source=>simp [ends,nearKeys,ownTape,NearMatch.sourceName]
  | single z Z m ih=>simpa [ends,nearKeys,ownTape,NearMatch.sourceName,insert_comm] using (congrArg (insert z) ih)
  | pair b B a A m ih=>simpa [ends,nearKeys,ownTape,NearMatch.sourceName,insert_comm] using (congrArg (fun e=>insert b (insert a e)) ih)

private def strict (A:Finset Nat) (v:Nat) := (A.filter (·<v)).card
private def closed (A:Finset Nat) (v:Nat) := (A.filter (·≤v)).card

private theorem strict_mono (A:Finset Nat) {a b : Nat} (ab:a≤b) : strict A a ≤ strict A b :=
  card_le_card (fun _ h=>mem_filter.2 ⟨(mem_filter.1 h).1,lt_of_lt_of_le (mem_filter.1 h).2 ab⟩)
private theorem closed_mono (A:Finset Nat) {a b : Nat} (ab:a≤b) : closed A a≤closed A b :=
  card_le_card (fun _ h=>mem_filter.2 ⟨(mem_filter.1 h).1,le_trans (mem_filter.1 h).2 ab⟩)

private theorem strict_step (A:Finset Nat) {a w b : Nat} (aw:a≤w) (wb:w<b) (mem:w∈A) :
    strict A a<strict A b := by
  apply card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun _ h=>mem_filter.2 ⟨(mem_filter.1 h).1,lt_trans (mem_filter.1 h).2 (aw.trans_lt wb)⟩,?_⟩)
  intro eq
  have here:w∈A.filter (·<b):=mem_filter.2 ⟨mem,wb⟩
  rw [←eq] at here
  exact (not_lt_of_ge aw) (mem_filter.1 here).2

private theorem closed_step (A:Finset Nat) {a w b : Nat} (aw:a<w) (wb:w≤b) (mem:w∈A) :
    closed A a<closed A b := by
  apply card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun _ h=>mem_filter.2 ⟨(mem_filter.1 h).1,le_trans (mem_filter.1 h).2 (aw.le.trans wb)⟩,?_⟩)
  intro eq
  have here:w∈A.filter (·≤b):=mem_filter.2 ⟨mem,wb⟩
  rw [←eq] at here
  exact aw.not_ge (mem_filter.1 here).2

private theorem cut_rise (Z:Finset Nat) {a b:Nat} {t:Tree}
    (ord:(a::(t.inorder++[b])).Pairwise (·<·)) (present:(cut Z b t).isSome=true) :
    fineColor Z a<fineColor Z b := by
  have data:=List.pairwise_cons.1 ord
  have ne:∃g∈t.inorder++[b],g∈Z:=by
    cases eq:cut Z b t with
    | none=>simp [eq] at present
    | some p=>
      have yes:p.last∈GapProjection.leaves (cut Z b t):=by simp [eq,GapProjection.leaves]
      rw [GapProjection.leaves_cut] at yes
      exact ⟨_,(List.mem_filter.1 yes).1,of_decide_eq_true (List.mem_filter.1 yes).2⟩
  obtain ⟨g,gm,marked⟩:=ne
  have gb:g≤b:=by
    rcases List.mem_append.1 gm with left|right
    · exact ((List.pairwise_append.1 data.2).2.2 _ left _ (List.mem_singleton_self _)).le
    · exact (List.mem_singleton.1 right).le
  exact GapProjection.fine_increase (data.1 g gm) gb marked

private theorem grouped_bound (m:NearMatch) (cap:Nat) (Z S L U D : Finset Nat)
    (cover:Covers Z S (m.before.inorder++[cap])) (ord:(m.before.inorder++[cap]).Pairwise (·<·))
    (lost:∀a b,(a,b)∈nearPairs m→b∉S→fineColor Z b∈L)
    (outside:∀y∈singleNames m,y∉S→fineColor Z y∈U)
    (inside:∀y∈singleNames m,y∈S→y∈D) :
    GapProjection.nearSingles Z cap m≤
      closed L (fineColor Z cap)+strict L (fineColor Z cap)+strict U (fineColor Z cap)+strict D cap := by
  induction m generalizing cap with
  | source=>simp [GapProjection.nearSingles]
  | single a A m ih=>
    have parse : (m.before.inorder++(a::(A.inorder++[cap]))).Pairwise (·<·):=by
      simpa [NearMatch.before,inorder,List.append_assoc] using ord
    have part:=(List.pairwise_append.1 parse).2.1
    have small:(m.before.inorder++[a]).Pairwise (·<·):=by
      exact (List.pairwise_append.1 (show ((m.before.inorder++[a])++(A.inorder++[cap])).Pairwise (·<·) by
        simpa [List.append_assoc] using parse)).1
    have cv:Covers Z S (m.before.inorder++[a]):=by
      apply Covers.prefix (v:=A.inorder++[cap])
      simpa [NearMatch.before,inorder,List.append_assoc] using cover
    have ac:a<cap:=(List.pairwise_cons.1 part).1 _ (by simp)
    have fc:=GapProjection.fine_monotone Z ac.le
    have previous:=ih a cv small lost
      (fun y ym=>outside y (mem_insert_of_mem ym)) (fun y ym=>inside y (mem_insert_of_mem ym))
    have l:=closed_mono L fc
    have r:=strict_mono L fc
    have u:=strict_mono U fc
    have d:=strict_mono D ac.le
    cases eq:cut Z cap A with
    | none=>simp only [GapProjection.nearSingles,eq,GapProjection.count,Option.isSome_none,Bool.false_eq_true,ite_false,add_zero];omega
    | some t=>
      simp only [GapProjection.nearSingles,eq,GapProjection.count,Option.isSome_some,ite_true]
      by_cases selected:a∈S
      · have step:=strict_step D le_rfl ac (inside a (mem_insert_self _ _) selected)
        omega
      · have rise:=cut_rise Z part (by simp [eq])
        have step:=strict_step U le_rfl rise (outside a (mem_insert_self _ _) selected)
        omega
  | pair b B a A m ih=>
    have prs : (m.before.inorder++(a::(A.inorder++(b::(B.inorder++[cap]))))).Pairwise (·<·):=by
      simpa [NearMatch.before,inorder,List.append_assoc] using ord
    have last:=(List.pairwise_append.1 prs).2.1
    have pB:=(List.pairwise_append.1 (List.pairwise_cons.1 last).2).2.1
    have pA:(a::(A.inorder++[b])).Pairwise (·<·):=by
      apply (List.pairwise_append.1 (show ((a::(A.inorder++[b]))++(B.inorder++[cap])).Pairwise (·<·) by
        simpa [List.append_assoc] using last)).1
    have small:(m.before.inorder++[a]).Pairwise (·<·):=by
      exact (List.pairwise_append.1 (show ((m.before.inorder++[a])++(A.inorder++b::(B.inorder++[cap]))).Pairwise (·<·) by
        simpa [List.append_assoc] using prs)).1
    have cv:Covers Z S (m.before.inorder++[a]):=by
      apply Covers.prefix (v:=A.inorder++b::(B.inorder++[cap]))
      simpa [NearMatch.before,inorder,List.append_assoc] using cover
    have ab:a<b:=(List.pairwise_cons.1 pA).1 _ (by simp)
    have bc:b<cap:=(List.pairwise_cons.1 pB).1 _ (by simp)
    have previous:=ih a cv small (fun x y e=>lost x y (List.mem_cons_of_mem _ e)) outside inside
    have fa:=GapProjection.fine_monotone Z ab.le
    have fb:=GapProjection.fine_monotone Z bc.le
    have l:=closed_mono L (fa.trans fb)
    have r:=strict_mono L (fa.trans fb)
    have u:=strict_mono U (fa.trans fb)
    have d:=strict_mono D (ab.trans bc).le
    by_cases marked:b∈S
    · have c:Covers Z S (((m.before.inorder++[a])++A.inorder)++b::(B.inorder++[cap])):=by
        simpa [NearMatch.before,inorder,List.append_assoc] using cover
      obtain ⟨mb,right⟩:=GapProjection.covers_base c marked
      have left:=GapProjection.has_leaf (t:=A) mb (List.mem_append_right _ (List.mem_singleton_self _))
      simp [GapProjection.nearSingles,GapProjection.single,left,right]
      omega
    · have member:=lost a b (List.mem_cons_self) marked
      cases ea:cut Z b A with
      | none=>
        cases eb:cut Z cap B with
        | none=>simp [GapProjection.nearSingles,GapProjection.single,ea,eb];omega
        | some t=>
          have rise:=cut_rise Z pB (by simp [eb])
          have step:=strict_step L fa rise member
          simp [GapProjection.nearSingles,GapProjection.single,ea,eb]
          omega
      | some t=>
        have rise:=cut_rise Z pA (by simp [ea])
        have step:=closed_step L rise fb member
        cases eb:cut Z cap B <;> simp [GapProjection.nearSingles,GapProjection.single,ea,eb] <;> omega

/-- For an unselected losing color, only its first and last gap crossings
can produce a projected single. Every actual selected losing pair is
retained as a complete pair. -/
theorem near_single_meter (m:NearMatch) (cap:Nat) (Z S L U D : Finset Nat)
    (cover:Covers Z S (m.before.inorder++[cap])) (ord:(m.before.inorder++[cap]).Pairwise (·<·))
    (lost:∀a b,(a,b)∈nearPairs m→b∉S→fineColor Z b∈L)
    (outside:∀y∈singleNames m,y∉S→fineColor Z y∈U)
    (inside:∀y∈singleNames m,y∈S→y∈D) :
    GapProjection.nearSingles Z cap m≤2*L.card+U.card+D.card := by
  have h:=grouped_bound m cap Z S L U D cover ord lost outside inside
  have a:closed L (fineColor Z cap)≤L.card:=card_filter_le _ _
  have b:strict L (fineColor Z cap)≤L.card:=card_filter_le _ _
  have c:strict U (fineColor Z cap)≤U.card:=card_filter_le _ _
  have d:strict D cap≤D.card:=card_filter_le _ _
  omega

#print axioms near_single_meter
end
end SplayLaminar.Packet
