import Geometry.TraversalPiecePalette
import Geometry.TraversalLossReceipt

/-! The literal issuing date and singleton/child cell of every true Greedy
contact. The rank partition is the pinned common geometric partition. -/
namespace DequeTraversal.Trace
open BinaryTree SplayTree SplayLaminar.Preorder SplayLaminar.Preorder.Retained
open SplayLaminar.Preorder.Retained.Geometric Finset
open DequeSplit.Fringe.Cut
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n : Nat}

private def witness (A : Trace n) (H : Execution) (x : Nat×Sum Nat Nat) : Nat :=
  if h:∃y,A.Hit x.1 y ∧ A.cellAt H x.1 y=x.2 then h.choose else 0

private theorem witness_spec (A : Trace n) (H : Execution) {x : Nat×Sum Nat Nat} (m : x∈A.cells H) :
    A.Hit x.1 (witness A H x) ∧ A.cellAt H x.1 (witness A H x)=x.2 := by
  obtain ⟨s,sm,eq⟩:=mem_image.1 m
  have ex:∃y,A.Hit x.1 y ∧ A.cellAt H x.1 y=x.2:=by
    cases eq;exact ⟨s.2,A.mem_contactSites.1 sm,rfl⟩
  simpa [witness,ex] using ex.choose_spec

private theorem cells_same (A : Trace n) (H : Execution) (G : StaticSchedule A H)
    {t y z : Nat} (yh : A.Hit t y) (zh : A.Hit t z)
    (same : color (keys (Geometric.owner H.input (A.src t)).top) y =
      color (keys (Geometric.owner H.input (A.src t)).top) z) :
    A.cellAt H t y=A.cellAt H t z := by
  let i : Fin H.dates:=⟨t,G.dates ▸ A.hit_time yh⟩
  let p:=Geometric.owner H.input (A.src t)
  have pm:p∈all H.input:=by
    have m:=(Geometric.owner_spec H.inputBST (request_in (H.row_mem i.isLt))).1
    change Geometric.owner H.input (H.word i)∈_ at m
    rwa [←G.source i] at m
  have name:(layout H).owner i=p.name:=by
    change (Geometric.owner H.input (H.word i)).name=p.name
    rw [←G.source i]
  by_cases yo:y∈p.top
  · exact congrArg _ ((own_color (keys_mem.2 yo)).1 same)
  by_cases zo:z∈p.top
  · exact congrArg _ (((own_color (keys_mem.2 zo)).1 same.symm).symm)
  · have rep:Geometric.owner H.input ((layout H).owner i)=p:=by rw [name,rep_named H pm]
    have eq:=(branch_color_of_member H i i rfl (G.subtree yh) (G.subtree zh)
      (by rwa [rep]) (by rwa [rep])).1 (by rwa [rep])
    rw [name] at eq
    simpa [cellAt,←show Geometric.owner H.input (A.src t)=p from rfl,yo,zo,p] using congrArg (Sum.inr (α:=Nat)) eq

private theorem pair_at (T : DequeSplit.Tree) (C : DequeSplit.Ceilings) (xs : List Int)
    (A : Trace T.size) (seg : A.Segment 0 (T.preorder 0))
    (rows : (List.range T.size).map A.touchedRanks=T.genRows C xs 0) {t : Nat} (valid : t<T.size) :
    (A.src t,A.touchedRanks t)∈T.pivotRows C xs 0 := by
  have index:t<((T.preorder 0).zip (T.genRows C xs 0)).length:=by simpa using valid
  have word:=seg t (by simpa using valid)
  simp only [Nat.zero_add] at word
  have atRow:(T.genRows C xs 0)[t]'(by simpa using valid)=A.touchedRanks t:=by
    have w:=congrArg (fun l : List (List Nat)=>l[t]?) rows.symm
    simp [List.getElem?_eq_getElem (by simpa using valid : t<(T.genRows C xs 0).length),
      List.getElem?_eq_getElem (by simpa using valid : t<(List.range T.size).length)] at w
    exact w
  have inside:=List.getElem_mem index
  rw [List.getElem_zip,←word,atRow] at inside
  exact inside

def frameCells (A : Trace n) (H : Execution) (p : Piece) :=
  (A.cells H).filter (fun x=>Geometric.owner H.input (A.src x.1)=p)

theorem frame_cells_bound (T : DequeSplit.Tree) (C : DequeSplit.Ceilings) (xs : List Int)
    (dim : xs.length=T.size) (ord : T.ordered) (fresh : T.Fresh xs)
    (A : Trace T.size) (seg : A.Segment 0 (T.preorder 0))
    (rows : (List.range T.size).map A.touchedRanks=T.genRows C xs 0)
    (p : Piece) (pm : p∈all (T.rankShape 0)) :
    (A.frameCells (forShape T) p).card≤pieceRate 1024*p.top.num_nodes := by
  let H:=forShape T
  have G:=StaticSchedule.of_segment seg
  have c:=typed pm
  obtain ⟨V,a,ys,va,ny,vo,vf,scope⟩:=T.subtree_profile C xs 0 p.ambient dim ord fresh c.whole
  have kept:Top p.top (V.rankShape a):=va ▸ c.kept
  obtain ⟨F,fg,ft⟩:=realize_top V a p.top kept
  have fs:F.high.size=p.top.num_nodes:=by rw [←ft,rankTop_num]
  have pos:F.high.size>0:=by
    rw [fs];cases eq:p.top with
    | nil=>exact (c.live eq).elim
    | node=>simp
  have fork:F.high.branchCount≤1024:=by
    have ff:=rankTop_forks F a;rw [ft] at ff;have lt:=c.forks;change (forksOf p.top).card<1024 at lt;omega
  have nd:ys.length=F.fine.size:=fg ▸ ny
  let col:=color (keys p.top)
  let enc:=fun x : Nat×Sum Nat Nat=>(A.src x.1,col (witness A H x))
  have mem (x : Nat×Sum Nat Nat) (xm : x∈A.frameCells H p) : enc x∈F.palette C ys a:=by
    obtain ⟨xreal,own⟩:=mem_filter.1 xm
    have hit:=(witness_spec A H xreal).1
    let i : Fin H.dates:=⟨x.1,G.dates ▸ A.hit_time hit⟩
    have q:=(Geometric.owner_spec H.inputBST (request_in (H.row_mem i.isLt))).2
    have sk:A.src x.1∈p.top:=by
      change H.word i∈(Geometric.owner H.input (H.word i)).top at q
      rw [←G.source i,own] at q
      exact q
    have key:=c.kept.retains sk
    have pair:=scope _ key (A.touchedRanks x.1) (pair_at T C xs A seg rows (A.hit_time hit))
    have localPair:=retain_pair F C ys a _ _ nd (ft ▸ sk) (fg ▸ pair)
    change (A.src x.1,col (witness A H x))∈table _ _
    rw [ft]
    apply table_mem localPair
    exact A.touchedRanks_mem.2 hit
  have inj:Set.InjOn enc (A.frameCells H p):=by
    intro x xm z zm e
    obtain ⟨xr,xo⟩:=mem_filter.1 xm
    obtain ⟨zr,zo⟩:=mem_filter.1 zm
    obtain ⟨xh,xc⟩:=witness_spec A H xr
    obtain ⟨zh,zc⟩:=witness_spec A H zr
    have h:=congrArg Prod.fst e
    have dates:x.1=z.1:=A.src_inj _ _ (A.hit_time xh) (A.hit_time zh) h
    apply Prod.ext dates
    rw [←xc,←zc,←dates]
    apply cells_same A H G xh (dates ▸ zh)
    rw [xo]
    exact congrArg Prod.snd e
  have exactCost:=piece_contacts_linear F C ys a 1024 nd (fg ▸ vo) (fg ▸ vf) fork pos
  exact (card_le_card_of_injOn enc mem inj).trans ((palette_le F C ys a nd).trans (fs ▸ exactCost))

private theorem frames_cover (A : Trace n) (H : Execution) (L : List Piece) :
    ((A.cells H).filter (fun x=>Geometric.owner H.input (A.src x.1)∈L)).card≤
      (L.map (fun p=>(A.frameCells H p).card)).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have eq:(A.cells H).filter (fun x=>Geometric.owner H.input (A.src x.1)∈p::L)=
        A.frameCells H p ∪ (A.cells H).filter (fun x=>Geometric.owner H.input (A.src x.1)∈L):=by
      ext x;simp [frameCells,and_or_left]
    rw [eq,List.map_cons,List.sum_cons]
    exact (card_union_le ..).trans (Nat.add_le_add_left ih _)

private theorem massOne (T : BinaryTree Nat) : mass (fun _=>1) T=T.num_nodes := by
  simpa [mass] using (SplayPath.preorder_perm T).length_eq.trans (num_nodes_eq_length_toKeyList T).symm

theorem native_cells_linear (T : DequeSplit.Tree) (C : DequeSplit.Ceilings) (xs : List Int)
    (dim : xs.length=T.size) (ord : T.ordered) (fresh : T.Fresh xs)
    (A : Trace T.size) (seg : A.Segment 0 (T.preorder 0))
    (rows : (List.range T.size).map A.touchedRanks=T.genRows C xs 0) :
    (A.cells (forShape T)).card≤pieceRate 1024*T.size := by
  let H:=forShape T
  let L:=all H.input
  have allMem (x : Nat×Sum Nat Nat) (xm : x∈A.cells H) : Geometric.owner H.input (A.src x.1)∈L:=by
    have h:=(witness_spec A H xm).1
    have G:=StaticSchedule.of_segment seg
    let i : Fin H.dates:=⟨x.1,G.dates ▸ A.hit_time h⟩
    have q:=Geometric.owner_spec H.inputBST (request_in (H.row_mem i.isLt))
    change Geometric.owner H.input (H.word i)∈_ ∧ _ at q
    exact G.source i ▸ q.1
  have cover:=frames_cover A H L
  rw [filter_eq_self.2 allMem] at cover
  have packed:=List.sum_le_sum (l:=L) (frame_cells_bound T C xs dim ord fresh A seg rows)
  have full:=parts_mass (Nat.log base H.input.num_nodes) H.input (fun _=>1)
  change ((all H.input).map (fun p=>mass (fun _=>1) p.top)).sum=mass (fun _=>1) H.input at full
  simp only [massOne] at full
  have scale (ls : List Piece) : (ls.map (fun p=>pieceRate 1024*p.top.num_nodes)).sum=
      pieceRate 1024*(ls.map (fun p=>p.top.num_nodes)).sum:=by
    induction ls <;> simp_all [Nat.mul_add]
  rw [scale,show (L.map (fun p=>p.top.num_nodes)).sum=H.input.num_nodes from full] at packed
  exact (cover.trans packed).trans_eq (congrArg (pieceRate 1024*·) (T.rankShape_num 0))

#print axioms native_cells_linear
end
end DequeTraversal.Trace
