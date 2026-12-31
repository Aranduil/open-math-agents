import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H1_R1

-- Credit: @wholien
/-! A cover of the order-20 graphs in @lfzax's degree-two reduction.
The neighbourhood encoding, traversal, normalization through order 13 and
edge sum are adapted from @bdolan02's H1, based on @Deldor14, @hafidh561
and @TheWaler (PR #146263). We extend the enumeration to order 17, then
use the independent five-sets and the edge budget to attach the final pair.
All relabellings and the cover itself are checked in the kernel.
Source: proofs/RamseyNumbers.ramsey_number_three_eight.R3.H1.R2.H1.R1.H1.lean -/
open SimpleGraph
namespace OMA.RamseyFinite

private def bits : List Bool → Nat
  | [] => 0
  | b::bs => 2 * bits bs + b.toNat

private theorem bits_append (a b : List Bool) : bits (a ++ b) = bits a + 2 ^ a.length * bits b := by
  induction a with
  | nil => simp [bits]
  | cons c a ih => simp [bits, ih, pow_succ]; ring

private theorem bits_replicate_false (n : Nat) : bits (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, bits, ih]

private theorem bits_replicate_true (n : Nat) : bits (List.replicate n true) + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, bits, pow_succ]; omega

private def encode {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] : List V → List Nat
  | [] => []
  | v::vs => bits (vs.map fun x => decide (G.Adj v x)) :: encode G vs

private def shifted : List Nat → List Nat
  | [] => []
  | s::ss => 2 ^ ss.length * s :: shifted ss

private def attach (blocks base : List Nat) : List Nat :=
  (2 ^ blocks.length - 1) :: (shifted blocks ++ base)

private theorem contacts {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (front base : List V) (hi : ∀ x ∈ front, ∀ y ∈ front, ¬ G.Adj x y) :
    encode G (front ++ base) =
      shifted (front.map fun x => bits (base.map fun y => decide (G.Adj x y))) ++ encode G base := by
  induction front with
  | nil => rfl
  | cons a as ih =>
    have nh (x) (hx : x∈as) := hi a (by simp) x (by simp [hx])
    have nils : as.map (fun x => decide (G.Adj a x)) = List.replicate as.length false := by
      apply List.eq_replicate_iff.mpr
      exact ⟨by simp, fun x hx => by obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx; simp [nh b hb]⟩
    simp [encode, shifted, bits_append, nils, bits_replicate_false,
      ih (fun x hx y hy => hi x (by simp [hx]) y (by simp [hy]))]

private theorem root_encoding {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V) (front base : List V) (hfront : ∀ x∈front, G.Adj r x)
    (hbase : ∀ x∈base, ¬ G.Adj r x) (ht : G.CliqueFree 3) :
    encode G (r::front++base) = attach
      (front.map fun x => bits (base.map fun y => decide (G.Adj x y))) (encode G base) := by
  have hf : front.map (fun x => decide (G.Adj r x)) = List.replicate front.length true := by
    apply List.eq_replicate_iff.mpr
    exact ⟨by simp, fun x hx => by obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx; simp [hfront b hb]⟩
  have hb : base.map (fun x => decide (G.Adj r x)) = List.replicate base.length false := by
    apply List.eq_replicate_iff.mpr
    exact ⟨by simp, fun x hx => by obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx; simp [hbase b hb]⟩
  have hi (x) (hx : x ∈ front) (y) (hy : y ∈ front) (h : G.Adj x y) : False :=
    G.isIndepSet_neighborSet_of_triangleFree ht r (hfront x hx) (hfront y hy) h.ne h
  simp [encode, attach, bits_append, hf, hb, bits_replicate_false, contacts G front base hi]
  have := bits_replicate_true front.length
  omega

private def mark {V : Type*} [DecidableEq V] (vs : List V) (s : Finset V) : Nat :=
  bits (vs.map fun x => decide (x ∈ s))

private theorem bit_form (b : Bool) (n : Nat) : Nat.bit b n = 2 * n + b.toNat := by
  cases b <;> simp [Nat.bit, Nat.two_mul]

private theorem and_mask {V : Type*} (vs : List V) (f g : V → Bool) :
    bits (vs.map f) &&& bits (vs.map g) = 0 ↔ ∀ x ∈ vs, f x = true → g x = false := by
  induction vs with
  | nil => simp [bits]
  | cons a l ih =>
    simp only [List.map_cons, bits, ← bit_form, Nat.land_bit, List.forall_mem_cons]
    rw [bit_form]
    cases f a <;> cases g a <;> simp [ih]

private def ind0 (p : Nat × Nat) : Nat × Nat := (2*p.1,p.2)
private def ind1 (p : Nat × Nat) : Nat × Nat := (2*p.1+1,p.2+1)

private def inds : List Nat → List (Nat × Nat)
  | [] => [(0,0)]
  | m::rows =>
    let t := inds rows
    t.map ind0 ++ (t.filter fun p => m &&& p.1 == 0).map ind1

private theorem mark_congr {V : Type*} [DecidableEq V] (vs : List V) (s t : Finset V)
    (h : ∀ x∈vs, x∈s ↔ x∈t) : mark vs s = mark vs t := by
  unfold mark
  congr 1
  exact List.map_congr_left (fun x hx => by simp only [h x hx])

private theorem inds_sound {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (vs : List V) (hn : vs.Nodup) {p : Nat × Nat} (hp : p ∈ inds (encode G vs)) :
    ∃ S : Finset V, S ⊆ vs.toFinset ∧ Gᶜ.IsClique (S : Set V) ∧ p = (mark vs S,S.card) := by
  induction vs generalizing p with
  | nil =>
    simp [encode,inds] at hp
    exact ⟨∅,by simp,by simp,by simp [hp,mark,bits]⟩
  | cons a l ih =>
    have hn' := List.nodup_cons.mp hn
    simp only [encode,inds,List.mem_append,List.mem_map,List.mem_filter] at hp
    rcases hp with ⟨q,hq,rfl⟩ | ⟨q,⟨hq,hd⟩,rfl⟩
    · obtain ⟨S,hS,hI,rfl⟩ := ih hn'.2 hq
      have ha : a ∉ S := fun h => hn'.1 (List.mem_toFinset.mp (hS h))
      exact ⟨S,by simpa using hS.trans (Finset.subset_insert a _),hI,by simp [ind0,mark,bits,ha]⟩
    · obtain ⟨S,hS,hI,rfl⟩ := ih hn'.2 hq
      have ha : a ∉ S := fun h => hn'.1 (List.mem_toFinset.mp (hS h))
      have hz := (and_mask l (fun x => decide (G.Adj a x)) (fun x => decide (x∈S))).mp (beq_iff_eq.mp hd)
      have hi : Gᶜ.IsClique (insert a S : Finset V) := by
        rw [Finset.coe_insert, SimpleGraph.isClique_insert_of_notMem ha]
        refine ⟨hI,fun x hx => ⟨?_,?_⟩⟩
        · exact fun e => ha (e ▸ hx)
        · intro adj
          have := hz x (List.mem_toFinset.mp (hS hx)) (by simpa using adj)
          exact (of_decide_eq_false this) hx
      have hm := mark_congr l (insert a S) S (by intro x hx; simp [show x ≠ a from fun e => hn'.1 (e ▸ hx)])
      refine ⟨insert a S, by simpa using Finset.insert_subset_insert a hS, hi, ?_⟩
      simp [ind1,mark,bits,Finset.card_insert_of_notMem ha] at hm ⊢
      omega

private theorem inds_complete {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (vs : List V) (hn : vs.Nodup) (S : Finset V) (hS : S ⊆ vs.toFinset) (hI : Gᶜ.IsClique (S : Set V)) :
    (mark vs S,S.card) ∈ inds (encode G vs) := by
  induction vs generalizing S with
  | nil =>
    have e : S=∅ := Finset.subset_empty.mp (by simpa using hS)
    simp [e,encode,inds,mark,bits]
  | cons a l ih =>
    have hn' := List.nodup_cons.mp hn
    simp only [encode,inds,List.mem_append,List.mem_map,List.mem_filter]
    by_cases ha : a ∈ S
    · let T := S.erase a
      have hT : T ⊆ l.toFinset := by
        intro x hx
        have m := Finset.mem_erase.mp hx
        have h := List.mem_cons.mp (List.mem_toFinset.mp (hS m.2))
        exact List.mem_toFinset.mpr (h.resolve_left m.1)
      have hI' := hI.subset (show (T : Set V) ⊆ (S : Set V) from Finset.erase_subset ..)
      have hmark := mark_congr l S T (by intro x hx; simp [T,show x≠a from fun e => hn'.1 (e ▸ hx)])
      have hcard : T.card + 1 = S.card := Finset.card_erase_add_one ha
      right
      refine ⟨(mark l T,T.card),⟨ih hn'.2 T hT hI', ?_⟩,?_⟩
      · apply beq_iff_eq.mpr
        apply (and_mask l (fun x => decide (G.Adj a x)) (fun x => decide (x∈T))).mpr
        intro x _ hx
        apply decide_eq_false
        intro hm
        have hmem := Finset.mem_erase.mp hm
        exact (hI ha hmem.2 hmem.1.symm).2 (of_decide_eq_true hx)
      · simp [ind1,mark,bits,ha,hcard] at hmark ⊢
        omega
    · have hT : S ⊆ l.toFinset := by
        intro x hx
        have h := List.mem_cons.mp (List.mem_toFinset.mp (hS hx))
        exact List.mem_toFinset.mpr (h.resolve_left (fun e => ha (e ▸ hx)))
      exact Or.inl ⟨_,ih hn'.2 S hT hI,by simp [ind0,mark,bits,ha]⟩


private def countBits : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,x => (x%2) + countBits n (x/2)

private def bump (m : Nat) : List Nat → List Nat
  | [] => []
  | x::xs => (x+m%2)::bump (m/2) xs

private def degrees : List Nat → List Nat
  | [] => []
  | m::ms => countBits ms.length m :: bump m (degrees ms)

private def sizeAt {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (x : V) :=
  (vs.filter fun y => decide (G.Adj x y)).length

private theorem half_step (x : Nat) : (2*x+1)/2=x := by omega

private theorem count_map {V : Type*} (vs : List V) (f : V → Bool) :
    countBits vs.length (bits (vs.map f)) = (vs.filter f).length := by
  induction vs with
  | nil => rfl
  | cons a l ih =>
    cases ha : f a <;> simp [countBits,bits,ha,ih,half_step]
    omega

private theorem bump_map {V : Type*} (vs : List V) (f : V → Bool) (d : V → Nat) :
    bump (bits (vs.map f)) (vs.map d) = vs.map (fun x => d x + (f x).toNat) := by
  induction vs with
  | nil => rfl
  | cons a l ih => cases ha : f a <;> simp [bump,bits,ha,ih,half_step]

private theorem encode_length {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) :
    (encode G vs).length=vs.length := by induction vs with | nil => rfl | cons a as ih => simp [encode,ih]

private theorem degrees_encode {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) :
    degrees (encode G vs) = vs.map (sizeAt G vs) := by
  induction vs with
  | nil => rfl
  | cons a l ih =>
    simp only [encode,degrees,encode_length,count_map,ih,bump_map,List.map_cons,List.cons.injEq]
    refine ⟨by simp [sizeAt], List.map_congr_left ?_⟩
    intro x _
    by_cases h : G.Adj a x <;> simp [sizeAt,h,G.adj_comm x a]

private theorem sizeAt_finset {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {vs : List V} (hn : vs.Nodup) (x : V) :
    sizeAt G vs x = (vs.toFinset.filter (G.Adj x)).card := by
  have h := List.toFinset_filter vs (fun y => decide (G.Adj x y))
  simp only [decide_eq_true_eq] at h
  rw [← h, List.toFinset_card_of_nodup (hn.filter _)]
  rfl


private def Small {V : Type*} (G : SimpleGraph V) (A : Finset V) (k : Nat) :=
  ∀ I ⊆ A, Gᶜ.IsClique (I : Set V) → I.card < k

private theorem row_mark {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (base : List V) (x : V) :
    bits (base.map fun y => decide (G.Adj x y)) = mark base (base.toFinset.filter (G.Adj x)) := by
  unfold mark
  congr 1
  exact List.map_congr_left (fun y hy => by simp [hy])

private theorem neighbors_small {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (A : Finset V) (x : V) :
    Gᶜ.IsClique ((A.filter (G.Adj x) : Finset V) : Set V) := by
  rw [G.isClique_compl]
  intro y hy z hz hn
  exact G.isIndepSet_neighborSet_of_triangleFree ht x (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2 hn

private theorem degrees_bound {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (A : Finset V) (k : Nat) (hs : Small G A k)
    (l : List V) (hn : l.Nodup) (hsub : l.toFinset ⊆ A) :
    (degrees (encode G l)).all (· < k) = true := by
  rw [degrees_encode, List.all_eq_true]
  intro y hy
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
  simp only [decide_eq_true_eq, sizeAt_finset G hn]
  exact hs _ ((Finset.filter_subset _ _).trans hsub) (neighbors_small G ht _ x)

private def okContacts (k : Nat) (isets : List (Nat × Nat)) (cs : List Nat) : Bool :=
  isets.all fun p => p.2 + (cs.filter fun v => v &&& p.1 == 0).length < k

private theorem ok_contacts {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (k : Nat) (hs : Small G A k) (front base : List V)
    (hn : (front++base).Nodup) (hsub : (front++base).toFinset ⊆ A)
    (hi : Gᶜ.IsClique (front.toFinset : Set V)) :
    okContacts k (inds (encode G base)) (front.map fun x => bits (base.map fun y => decide (G.Adj x y))) := by
  rw [okContacts,List.all_eq_true]
  intro q hq
  obtain ⟨hh,hb,hd⟩ := List.nodup_append.mp hn
  obtain ⟨S,hS,hI,rfl⟩ := inds_sound G base hb hq
  let pred (v : V) : Bool := bits (base.map fun y => decide (G.Adj v y)) &&& mark base S == 0
  let F := front.filter pred
  have hF (x) (hx : x∈F) : x∈front := (List.mem_filter.mp hx).1
  have sep (x) (hx : x∈F) (y) (hy : y∈S) : Gᶜ.Adj x y := by
    have hx' := List.mem_filter.mp hx
    have hy' := List.mem_toFinset.mp (hS hy)
    have neq : x ≠ y := hd x hx'.1 y hy'
    exact ⟨neq,fun ha => by
      have e := (and_mask base (fun z => decide (G.Adj x z)) (fun z => decide (z ∈ S))).mp
        (beq_iff_eq.mp hx'.2) y hy' (by simpa using ha)
      exact of_decide_eq_false e hy⟩
  have sub : F.toFinset ∪ S ⊆ A := by
    apply Finset.union_subset
    · exact fun x hx => hsub (by simp [hF x (List.mem_toFinset.mp hx)])
    · exact fun x hx => hsub (by simp [List.mem_toFinset.mp (hS hx)])
  have together : Gᶜ.IsClique ((F.toFinset ∪ S : Finset V) : Set V) := by
    rw [Finset.coe_union, SimpleGraph.IsClique, Set.pairwise_union]
    refine ⟨hi.subset ?_,hI,?_⟩
    · exact fun x hx => List.mem_toFinset.mpr (hF x (List.mem_toFinset.mp hx))
    · intro x hx y hy _
      exact ⟨sep x (List.mem_toFinset.mp hx) y hy,(sep x (List.mem_toFinset.mp hx) y hy).symm⟩
  have dis : Disjoint F.toFinset S := Finset.disjoint_left.mpr fun x hx hy =>
    (sep x (List.mem_toFinset.mp hx) x hy).ne rfl
  have w := hs _ sub together
  rw [Finset.card_union_of_disjoint dis,List.toFinset_card_of_nodup (hh.filter _)] at w
  simp only [decide_eq_true_eq,List.filter_map,List.length_map]
  change S.card + F.length < k
  simpa only [F, Nat.add_comm S.card] using w


private theorem bit_and {α : Type*} (l : List α) (f g : α → Bool) :
    bits (l.map f) &&& bits (l.map g) = bits (l.map fun x => f x && g x) := by
  induction l with
  | nil => simp [bits]
  | cons a l ih => simp only [List.map_cons,bits,← bit_form,Nat.land_bit,ih]

private theorem bit_or {α : Type*} (l : List α) (f g : α → Bool) :
    bits (l.map f) ||| bits (l.map g) = bits (l.map fun x => f x || g x) := by
  induction l with
  | nil => simp [bits]
  | cons a l ih => simp only [List.map_cons,bits,← bit_form,Nat.lor_bit,ih]

private def compat (I : List (Nat × Nat)) (a : Nat) := bits (I.map fun p => a &&& p.1 == 0)
private def universal (I : List (Nat × Nat)) := bits (I.map fun _=>true)
private def threshold (k : Nat) (I : List (Nat × Nat)) (acc : List Nat) (j : Nat) :=
  bits (I.map fun p => decide (k≤p.2 + (acc.filter fun a => a &&& p.1 == 0).length+j))

private theorem saturated (k : Nat) (I : List (Nat × Nat)) (acc : List Nat) (j : Nat) (h : k≤j) :
    threshold k I acc j=universal I := by
  unfold threshold universal
  congr 1
  apply List.map_congr_left
  intro p _
  simp only [decide_eq_true_eq]; omega

private theorem threshold_cons (k : Nat) (I : List (Nat × Nat)) (a : Nat) (acc : List Nat) (j : Nat) :
    threshold k I (a::acc) j = threshold k I acc j ||| (compat I a &&& threshold k I acc (j+1)) := by
  unfold threshold compat
  rw [bit_and,bit_or]
  congr 1
  apply List.map_congr_left
  intro p _
  apply Bool.eq_iff_iff.mpr
  by_cases e : a &&& p.1=0 <;> simp [e] <;> omega

private def cells (k : Nat) (I : List (Nat × Nat)) (acc : List Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,j => threshold k I acc j :: cells k I acc n (j+1)

private def tick (u m : Nat) : List Nat → List Nat
  | [] => []
  | a::as => (a ||| (m &&& as.headD u)) :: tick u m as

private theorem tick_cells (k : Nat) (I : List (Nat × Nat)) (acc : List Nat) (a n j : Nat) (h : k ≤ j+n) :
    tick (universal I) (compat I a) (cells k I acc n j) = cells k I (a::acc) n j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    simp only [cells,tick,List.cons.injEq]
    refine ⟨?_,ih (j+1) (by omega)⟩
    rw [threshold_cons]
    cases n with
    | zero => simp [cells,saturated k I acc (j+1) (by omega)]
    | succ n => rfl

private theorem can_add (k : Nat) (I : List (Nat × Nat)) (acc : List Nat) (a : Nat)
    (h : okContacts k I (a::acc)) : compat I a &&& threshold k I acc 1=0 := by
  apply (and_mask I _ _).mpr
  intro p hp e
  have b := List.all_eq_true.mp h p hp
  simp only [List.filter_cons,e,if_true,List.length_cons,decide_eq_true_eq] at b
  apply decide_eq_false
  omega

private def traverse (u : Nat) (ending : List (Nat × Nat) → Bool) :
    Nat → List (Nat × Nat) → Nat → List (Nat × Nat) → List Nat → List (List (Nat × Nat))
  | 0,_,_,acc,_ => if ending acc then [acc] else []
  | fuel+1,opts,lo,acc,st =>
    let good := opts.filter fun a => lo ≤ a.1 && a.2 &&& st.headD u == 0
    good.flatMap fun a => traverse u ending fuel good a.1 (a::acc) (tick u a.2 st)

private theorem traverse_complete (opts : List (Nat × Nat)) (I : List (Nat × Nat)) (k : Nat) (hk : 0<k)
    (ending : List (Nat × Nat) → Bool) (next acc : List (Nat × Nat)) (lo : Nat)
    (hc : ∀ a∈next,a∈opts) (vals : ∀ a∈next,a.2=compat I a.1)
    (hl : ∀ a∈next,lo≤a.1) (hs : next.Pairwise (fun a b => a.1 ≤ b.1))
    (hg : ∀ u w,next=u++w → okContacts k I ((u.reverse++acc).map Prod.fst)) (hf : ending (next.reverse++acc)) :
    next.reverse++acc ∈ traverse (universal I) ending next.length opts lo acc (cells k I (acc.map Prod.fst) k 1) := by
  induction next generalizing acc lo opts with
  | nil => simpa [traverse,hf] using hf
  | cons a rest ih =>
    simp only [List.length_cons,traverse,List.mem_flatMap]
    have hd : (cells k I (acc.map Prod.fst) k 1).headD (universal I)=threshold k I (acc.map Prod.fst) 1 := by
      cases k with | zero => omega | succ k => rfl
    rw [hd]
    have live (v) (hv : v ∈ a::rest) : v ∈ opts.filter (fun x => lo ≤ x.1 && x.2 &&& threshold k I (acc.map Prod.fst) 1 == 0) := by
      refine List.mem_filter.mpr ⟨hc v hv, Bool.and_eq_true_iff.mpr ⟨decide_eq_true (hl v hv),?_⟩⟩
      rw [vals v hv,beq_iff_eq]
      apply can_add
      have sub : (v::acc).Sublist ((a::rest).reverse++acc) := by
        exact (List.singleton_sublist.mpr (List.mem_reverse.mpr hv)).append_right acc
      have big := hg (a::rest) [] (by simp)
      rw [okContacts,List.all_eq_true] at big ⊢
      intro p hp
      have le := ((sub.map Prod.fst).filter (fun v => v &&& p.1 == 0)).length_le
      exact decide_eq_true (lt_of_le_of_lt (Nat.add_le_add_left le p.2) (of_decide_eq_true (big p hp)))
    refine ⟨a,live a (by simp),?_⟩
    rw [vals a (by simp),tick_cells k I (acc.map Prod.fst) a.1 k 1 (by omega)]
    simpa [List.append_assoc] using ih _ (a::acc) a.1 (fun x hx => live x (by simp [hx]))
      (fun x hx => vals x (by simp [hx])) (List.pairwise_cons.mp hs).1 (List.pairwise_cons.mp hs).2
      (by intro u w h; simpa [List.append_assoc] using hg (a::u) w (by simp [h]))
      (by simpa [List.append_assoc] using hf)


private def contactsOf {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (base front : List V) :=
  front.map fun x => bits (base.map fun y => decide (G.Adj x y))

private def usable (k d : Nat) (base : List Nat) : List Nat :=
  ((inds base).filter fun p => d ≤ p.2+1 && p.2+1 < k).map Prod.fst

private def guardRows (k : Nat) (base : List Nat) (isets : List (Nat × Nat)) (cs : List Nat) :=
  okContacts k isets cs && (degrees (shifted cs ++ base)).all (·<k)

private def tagged (k d : Nat) (base : List Nat) :=
  (usable k d base).map fun x => (x,compat (inds base) x)

private def assemble (k d : Nat) (base : List Nat) (opts : List (Nat × Nat)) (bits0 : Nat) (lims : List Nat) :=
  let ending := fun cs : List (Nat × Nat) => (degrees (attach (cs.reverse.map Prod.fst) base)).all (d≤·)
  (traverse bits0 ending d opts 0 [] lims).map (fun cs => attach (cs.reverse.map Prod.fst) base)

private def grow (k d : Nat) (base : List Nat) : List (List Nat) :=
  assemble k d base (tagged k d base) (universal (inds base)) (cells k (inds base) [] k 1)

private theorem extension_core {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (k d : Nat) (ht : G.CliqueFree 3) (hs : Small G A k)
    (r : V) (front base : List V) (hn : (r::front++base).Nodup)
    (hall : (r::front++base).toFinset=A) (hd : front.length=d)
    (ha : ∀ x∈front,G.Adj r x) (hb : ∀ x∈base,¬G.Adj r x)
    (hcount : ∀ x∈front,d≤ sizeAt G base x+1 ∧ sizeAt G base x+1 < k)
    (hmin : ∀ x∈A,d≤(A.filter (G.Adj x)).card)
    (horder : (contactsOf G base front).Pairwise (·≤·)) :
    (contactsOf G base front).length = d ∧
    (∀ x ∈ contactsOf G base front, x ∈ usable k d (encode G base)) ∧
    (∀ (u w : List Nat), contactsOf G base front = u++w →
      guardRows k (encode G base) (inds (encode G base)) u) ∧
    encode G (r::front++base) = attach (contactsOf G base front) (encode G base) := by
  let cs := contactsOf G base front
  have split := root_encoding G r front base ha hb ht
  change encode G (r::front++base) = attach cs (encode G base) at split
  have hbnd := (List.nodup_append.mp (List.nodup_cons.mp hn).2).2.1
  have hc (s) (mem : s ∈ cs) : s ∈ usable k d (encode G base) := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    let S := base.toFinset.filter (G.Adj x)
    have row := inds_complete G base hbnd S (Finset.filter_subset ..) (neighbors_small G ht _ x)
    have m := hcount x hx
    rw [sizeAt_finset G hbnd] at m
    change bits (base.map fun y => decide (G.Adj x y)) ∈ _
    rw [row_mark]
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨row,by simpa [S] using m⟩,rfl⟩
  have guard_ (u w : List Nat) (h : cs=u++w) : guardRows k (encode G base) (inds (encode G base)) u := by
    let sl := front.take u.length
    have hu : contactsOf G base sl = u := by
      change (front.take u.length).map _=u
      rw [List.map_take, show front.map _=u++w from h, List.take_left]
    have ssub := (List.take_sublist u.length front).append (List.Sublist.refl base)
    have nodup : (sl++base).Nodup := (List.nodup_cons.mp hn).2.sublist ssub
    have sub : (sl++base).toFinset ⊆ A := by
      intro x hx
      rw [← hall]
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (ssub.subset (List.mem_toFinset.mp hx)))
    have ha' (x) (hx : x∈sl) := ha x ((List.take_sublist u.length front).subset hx)
    have indep : Gᶜ.IsClique (sl.toFinset : Set V) := by
      rw [G.isClique_compl]
      intro x hx y hy hxy
      exact G.isIndepSet_neighborSet_of_triangleFree ht r (ha' x (List.mem_toFinset.mp hx)) (ha' y (List.mem_toFinset.mp hy)) hxy
    have em := contacts G sl base (by intro x hx y hy adj; exact G.isIndepSet_neighborSet_of_triangleFree ht r (ha' x hx) (ha' y hy) adj.ne adj)
    change encode G (sl++base)=shifted (contactsOf G base sl)++encode G base at em
    rw [← hu]
    apply Bool.and_eq_true_iff.mpr
    refine ⟨ok_contacts G A k hs sl base nodup sub indep,?_⟩
    rw [← em]
    exact degrees_bound G ht A k hs _ nodup sub
  exact ⟨by simp [cs,contactsOf,hd], hc, guard_, split⟩

private theorem grow_complete {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (k d : Nat) (ht : G.CliqueFree 3) (hs : Small G A k)
    (r : V) (front base : List V) (hn : (r::front++base).Nodup)
    (hall : (r::front++base).toFinset=A) (hd : front.length=d)
    (ha : ∀ x∈front,G.Adj r x) (hb : ∀ x∈base,¬G.Adj r x)
    (hcount : ∀ x∈front,d≤ sizeAt G base x+1 ∧ sizeAt G base x+1 < k)
    (hmin : ∀ x∈A,d≤(A.filter (G.Adj x)).card)
    (horder : (contactsOf G base front).Pairwise (·≤·)) :
    encode G (r::front++base) ∈ grow k d (encode G base) := by
  obtain ⟨hcore_len, hcore_usable, hcore_guard, hcore_split⟩ :=
    extension_core G A k d ht hs r front base hn hall hd ha hb hcount hmin horder
  let cs := contactsOf G base front
  have split : encode G (r::front++base) = attach cs (encode G base) := hcore_split
  have hc : ∀ s ∈ cs, s ∈ usable k d (encode G base) := hcore_usable
  have guard_ : ∀ (u w : List Nat), cs=u++w → guardRows k (encode G base) (inds (encode G base)) u := hcore_guard
  have csl : cs.length=d := hcore_len
  have final_ : (degrees (attach cs (encode G base))).all (d≤·) = true := by
    rw [← split,degrees_encode,List.all_eq_true]
    intro n hh
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hh
    simpa only [decide_eq_true_eq,sizeAt_finset G hn,hall] using hmin x (hall ▸ List.mem_toFinset.mpr hx)
  let base' := encode G base
  let tag (x : Nat) := (x,compat (inds base') x)
  let ts := cs.map tag
  have ret (ss : List Nat) : (ss.map tag).map Prod.fst = ss := by simp [tag,Function.comp_def]
  have tg (a) (ma : a∈ts) : a ∈ tagged k d base' := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ma
    exact List.mem_map.mpr ⟨x,hc x hx,rfl⟩
  have gg (u w : List (Nat × Nat)) (h : ts=u++w) : okContacts k (inds base') (u.reverse.map Prod.fst) := by
    let sl := cs.take u.length
    have split_ : cs=sl++cs.drop u.length := (List.take_append_drop u.length cs).symm
    have hu : sl.map tag=u := by
      change (cs.take u.length).map tag=u
      rw [List.map_take,show cs.map tag=u++w from h,List.take_left]
    have gh := Bool.and_eq_true_iff.mp (guard_ sl (cs.drop u.length) split_)
    rw [← hu,List.map_reverse,ret]
    simpa [okContacts] using gh.1
  have tslen : ts.length=d := by simp [ts,csl]
  have tsord : ts.Pairwise (fun a b => a.1 ≤ b.1) := List.pairwise_map.mpr horder
  rw [split]
  apply List.mem_map.mpr
  refine ⟨ts.reverse,?_,by simp [ts,ret]⟩
  have hk : 0<k := hs ∅ (by simp) (by simp)
  simpa only [List.append_nil,tslen,List.map_nil] using traverse_complete (tagged k d base') (inds base') k hk
    (fun u => (degrees (attach (u.reverse.map Prod.fst) base')).all (d≤·)) ts [] 0 tg
    (by intro a ha; obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha; rfl) (by simp) tsord
    (by simpa using gg) (by simpa only [List.append_nil,List.reverse_reverse,ts,ret,base'] using final_)

private def levels (norm : List Nat → List Nat) : Nat → Nat → Nat → List (List Nat)
  | 0,_,_ => []
  | k+1,n,cap => if n=0 then [[]] else
    ((List.range (min cap (min k (n-1)) + 1)).flatMap fun d =>
      (levels norm k (n-1-d) (k-1)).flatMap fun base => (grow (k+1) d base).map norm).eraseDups

private theorem sorted_neigh {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : Finset V) (base : List V) :
    ∃ l : List V, l.Nodup ∧ l.toFinset=N ∧ (contactsOf G base l).Pairwise (·≤·) := by
  let key (x : V) := bits (base.map fun y => decide (G.Adj x y))
  let ord (a b : V) := decide (key a ≤ key b)
  let l := N.toList.mergeSort ord
  have h := List.mergeSort_perm N.toList ord
  refine ⟨l,h.nodup_iff.mpr N.nodup_toList,?_,?_⟩
  · ext x
    simp [l]
  · have htr (a b c) : ord a b → ord b c → ord a c := by simp only [ord,decide_eq_true_eq]; omega
    have htot (a b) : ord a b || ord b a := by simp [ord,le_total]
    have sort_ := List.pairwise_mergeSort htr htot N.toList
    apply List.pairwise_map.mpr
    simpa only [ord,decide_eq_true_eq] using sort_

private theorem split_data {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (pool : Nat → List (List Nat)) (ok : Nat → Prop)
    (k : Nat) (A : Finset V) (non : A.Nonempty) (cap : Nat) (hs : Small G A (k+1))
    (hu : A.Nonempty → ∃ x∈A,(A.filter (G.Adj x)).card ≤ cap)
    (cond : ∀ x∈A, (A.filter (G.Adj x)).card ≤ cap → ok (A.filter (G.Adj x)).card)
    (hrec : ∀ (B : Finset V), (∃ d, ok d ∧ B.card = A.card-1-d) → Small G B k →
      (B.Nonempty → ∃ x∈B,(B.filter (G.Adj x)).card ≤ k-1) →
      ∃ base : List V, base.Nodup ∧ base.toFinset=B ∧
        encode G base ∈ pool B.card) :
    ∃ (r : V) (front base : List V) (d : Nat),
      (r::front++base).Nodup ∧ (r::front++base).toFinset=A ∧ front.length=d ∧ ok d ∧ d ≤ min cap (min k (A.card-1)) ∧
      (∀ x∈front, G.Adj r x) ∧ (∀ x∈base, ¬G.Adj r x) ∧
      (∀ x∈front, d≤ sizeAt G base x+1 ∧ sizeAt G base x+1 < k+1) ∧
      (∀ x∈A, d≤(A.filter (G.Adj x)).card) ∧
      (contactsOf G base front).Pairwise (·≤·) ∧
      encode G base ∈ pool (A.card-1-d) := by
    obtain ⟨r,hr,hmin⟩ := A.exists_min_image (fun x => (A.filter (G.Adj x)).card) non
    let N := A.filter (G.Adj r)
    let B := A \ insert r N
    let d := N.card
    have hNr : r∉N := by simp [N]
    have hNA : N⊆A := Finset.filter_subset ..
    have hBA : B⊆A := Finset.sdiff_subset
    have hdk : d≤k := Nat.le_of_lt_succ (hs N hNA (neighbors_small G ht A r))
    have hBcard : B.card + d + 1 = A.card := by
      have hh := Finset.card_sdiff_add_card_eq_card (Finset.insert_subset hr hNA)
      rw [Finset.card_insert_of_notMem hNr] at hh
      omega
    have hu' : d ≤ min cap (min k (A.card-1)) := le_min (by obtain ⟨x,hx,hh⟩ := hu non; exact (hmin x hx).trans hh) (le_min hdk (Nat.le_sub_one_of_lt (by omega)))
    have rB : r∉B := by simp [B]
    have hbase (x) (hx : x∈B) : ¬G.Adj r x := by
      have h := Finset.mem_sdiff.mp hx
      exact fun ha => h.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨h.1,ha⟩))
    have noK : Small G B k := by
      intro S hS hI
      have rn : r∉S := fun h => rB (hS h)
      have indep : Gᶜ.IsClique (insert r S : Finset V) := by
        rw [Finset.coe_insert,SimpleGraph.isClique_insert_of_notMem rn]
        exact ⟨hI,fun x hx => ⟨fun e => rn (e ▸ hx),hbase x (hS hx)⟩⟩
      have hh := hs (insert r S) (Finset.insert_subset hr (hS.trans hBA)) indep
      rw [Finset.card_insert_of_notMem rn] at hh
      omega
    obtain ⟨base,hbn,hb,cls⟩ := hrec B ⟨d,cond r hr (le_trans hu' (min_le_left ..)),by omega⟩ noK (by
      rintro ⟨x,hx⟩
      have mm := noK (B.filter (G.Adj x)) (Finset.filter_subset ..) (neighbors_small G ht B x)
      exact ⟨x,hx,by omega⟩)
    obtain ⟨front,hfn,hf,sorted_⟩ := sorted_neigh G N base
    have ha (x) (hx : x∈front) : G.Adj r x := (Finset.mem_filter.mp (hf ▸ List.mem_toFinset.mpr hx)).2
    have hnot (x) (hx : x∈base) := hbase x (hb ▸ List.mem_toFinset.mpr hx)
    have dl : front.length=d := by rw [← List.toFinset_card_of_nodup hfn,hf]
    have nodup : (r::front++base).Nodup := by
      apply List.nodup_cons.mpr
      constructor
      · change r ∉ front++base
        rw [List.mem_append,not_or]
        exact ⟨fun h => hNr (hf ▸ List.mem_toFinset.mpr h), fun h => rB (hb ▸ List.mem_toFinset.mpr h)⟩
      · exact List.nodup_append.mpr ⟨hfn,hbn,fun x hx y hy e => hnot y hy (e ▸ ha x hx)⟩
    have cover : (r::front++base).toFinset=A := by
      ext x
      simp only [List.toFinset_cons,List.toFinset_append,hf,hb,B,Finset.mem_insert,Finset.mem_union,Finset.mem_sdiff]
      have h1 : x=r → x∈A := fun h => h ▸ hr
      have h2 : x∈N → x∈A := fun h => hNA h
      grind
    have hcount (x) (hx : x∈front) : d≤ sizeAt G base x+1 ∧ sizeAt G base x+1 < k+1 := by
      have xN : x∈N := hf ▸ List.mem_toFinset.mpr hx
      have adj := ha x hx
      have eq : A.filter (G.Adj x)=insert r (B.filter (G.Adj x)) := by
        ext y
        simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_sdiff,B]
        constructor
        · rintro ⟨yA,xy⟩
          by_cases yr : y=r
          · exact Or.inl yr
          · exact Or.inr ⟨⟨yA,not_or.mpr ⟨yr,fun yN => G.isIndepSet_neighborSet_of_triangleFree ht r adj (Finset.mem_filter.mp yN).2 xy.ne xy⟩⟩,xy⟩
        · rintro (rfl|⟨⟨yA,_⟩,xy⟩)
          · exact ⟨hr,adj.symm⟩
          · exact ⟨yA,xy⟩
      have mm := hmin x (hNA xN)
      have mx := hs (A.filter (G.Adj x)) (Finset.filter_subset ..) (neighbors_small G ht A x)
      have rn : r∉B.filter (G.Adj x) := fun h => rB (Finset.mem_filter.mp h).1
      rw [eq,Finset.card_insert_of_notMem rn] at mm mx
      rw [sizeAt_finset G hbn,hb]
      exact ⟨mm,mx⟩
    have hcls : encode G base ∈ pool (A.card-1-d) := by
      simpa only [show A.card-1-d=B.card by omega] using cls
    exact ⟨r, front, base, d, nodup, cover, dl, cond r hr (le_trans hu' (min_le_left ..)), hu', ha, hnot, hcount, hmin, sorted_, hcls⟩

private theorem levels_complete {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (norm : List Nat → List Nat)
    (hnorm : ∀ l : List V, ∃ l' : List V, l'.Perm l ∧ encode G l'=norm (encode G l))
    (k : Nat) (A : Finset V) (cap : Nat) (hs : Small G A k)
    (hu : A.Nonempty → ∃ x∈A,(A.filter (G.Adj x)).card ≤ cap) :
    ∃ vs : List V, vs.Nodup ∧ vs.toFinset=A ∧ encode G vs ∈ levels norm k A.card cap := by
  induction k generalizing A cap with
  | zero => have h := hs ∅ (by simp) (by simp); simp at h
  | succ k ih =>
    by_cases empty : A=∅
    · subst A; exact ⟨[],by simp,by simp,by simp [encode,levels]⟩
    have non := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨r, front, base, d, nodup, cover, dl, _, hu', ha, hnot, hcount, hmin, sorted_, cls⟩ :=
      split_data G ht (fun n => levels norm k n (k-1)) (fun _ => True) k A non cap hs hu (by simp) (fun B _ noK huB => ih B (k-1) noK huB)
    have grown := grow_complete G A (k+1) d ht hs r front base nodup cover dl ha hnot hcount hmin sorted_
    obtain ⟨l,hperm,heq⟩ := hnorm (r::front++base)
    refine ⟨l,hperm.nodup_iff.mpr nodup,?_,?_⟩
    · rw [← cover]
      ext x
      exact List.mem_toFinset.trans (hperm.mem_iff.trans List.mem_toFinset.symm)
    · rw [heq,levels,if_neg (Finset.card_ne_zero.mpr non)]
      apply List.mem_eraseDups.mpr
      apply List.mem_flatMap.mpr
      refine ⟨d,List.mem_range.mpr (Nat.lt_succ_of_le hu'),List.mem_flatMap.mpr ⟨encode G base,?_,List.mem_map.mpr ⟨_,grown,rfl⟩⟩⟩
      exact cls


private def swapAt {α : Type*} : Nat → List α → List α
  | 0,x::y::xs => y::x::xs
  | i+1,x::xs => x::swapAt i xs
  | _,l => l

private theorem swap_perm {α : Type*} (i : Nat) (l : List α) : (swapAt i l).Perm l := by
  induction i generalizing l with
  | zero => cases l with | nil => rfl | cons a l => cases l with | nil => rfl | cons b l => exact List.Perm.swap a b l
  | succ i ih => cases l with | nil => rfl | cons a l => exact List.Perm.cons a (ih l)

private def exchange : Nat → Nat → Nat
  | 0,x => 4*(x/4)+2*(x%2)+((x/2)%2)
  | i+1,x => 2*exchange i (x/2)+x%2

private theorem bits_swap (i : Nat) (l : List Bool) (h : i+2≤l.length) :
    bits (swapAt i l)=exchange i (bits l) := by
  induction i generalizing l with
  | zero =>
    obtain ⟨a,b,l,rfl⟩ : ∃ a b t,l=a::b::t := by cases l with | nil => simp at h | cons a l => cases l with | nil => simp at h | cons b t => exact ⟨_,_,_,rfl⟩
    cases a <;> cases b <;> simp [swapAt,bits,exchange] <;> omega
  | succ i ih =>
    cases l with
    | nil => simp at h
    | cons a t =>
      have e := ih t (by simp at h; omega)
      cases a <;> simp [swapAt,bits,exchange,half_step,e]

private theorem swap_map {α β : Type*} (f : α→β) (i : Nat) (l : List α) :
    (swapAt i l).map f=swapAt i (l.map f) := by
  induction i generalizing l with
  | zero => cases l with | nil => rfl | cons a l => cases l <;> rfl
  | succ i ih => cases l with | nil => rfl | cons a l => simp [swapAt,ih]

private def swapCode : Nat → List Nat → List Nat
  | 0,p::q::rs => (p%2+2*q)::(p/2)::rs
  | i+1,p::rs => exchange i p :: swapCode i rs
  | _,l => l

private theorem swap_encode {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Nat) (l : List V) (h : i+2≤l.length) : encode G (swapAt i l) = swapCode i (encode G l) := by
  induction i generalizing l with
  | zero =>
    obtain ⟨a,b,t,rfl⟩ : ∃ a b t,l=a::b::t := by cases l with | nil => simp at h | cons a l => cases l with | nil => simp at h | cons b t => exact ⟨_,_,_,rfl⟩
    by_cases adj : G.Adj a b <;> simp [swapAt,swapCode,encode,bits,adj,G.adj_comm b a,Nat.add_comm]
    omega
  | succ i ih =>
    cases l with
    | nil => simp at h
    | cons a t =>
      have hi : i+2≤t.length := by simp at h; omega
      simp only [swapAt,encode,swap_map,swapCode,List.cons.injEq]
      exact ⟨bits_swap i _ (by simpa using hi),ih t hi⟩

private def relabel (swaps rows : List Nat) :=
  swaps.foldl (fun l i => if i+2≤l.length then swapCode i l else l) rows

private theorem relabel_real {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (swaps : List Nat) (l : List V) : ∃ l', l'.Perm l ∧ encode G l'=relabel swaps (encode G l) := by
  induction swaps generalizing l with
  | nil => exact ⟨l,.refl _,rfl⟩
  | cons i is ih =>
    by_cases hi : i+2≤l.length
    · obtain ⟨t,ht,he⟩ := ih (swapAt i l)
      exact ⟨t,ht.trans (swap_perm ..),by simpa [relabel,encode_length,hi,swap_encode G i l hi] using he⟩
    · simpa [relabel,encode_length,hi] using ih l


private def renumber : List Nat → List Nat
  | [1,2,1,0] => [2]
  | [1,2,3,2,2,1,0] => [2,4]
  | [1,4,3,2,2,1,0] => [3,2,5,4]
  | [1,8,3,2,2,1,0] => [4,3,2,3,5,4]
  | [1,9,3,2,2,1,0] => [2,4]
  | [1,12,3,2,2,1,0] => [5,4,3,2,4,3,5,4]
  | [1,16,3,2,2,1,0] => [5,4,3,2,4,3,5,4]
  | [1,17,3,2,2,1,0] => [3,2,5,4]
  | [1,18,3,2,2,1,0] => [4,3,2,3,5,4]
  | [3,2,2,3,2,1,0] => [5,4,3,2,1,0,5,4,3,2,1,5,4,3,2,5,4,3,4]
  | [3,2,4,3,2,1,0] => [5,4,3,2,1,0,4,3,2,1,5,4,3,2,5,4,3,4]
  | [3,2,6,3,2,1,0] => [5,4,3,2,1,0,4,3,2,1,5,4,3,2,4,3]
  | [3,2,10,1,1,1,0] => [4,3,2,1,0,5,4,3,2,1,5,4,3,2,4,3]
  | [3,4,8,3,2,1,0] => [4,3,2,1,0,3,2,1,5,4,3,2,5,4,3,4]
  | [3,4,9,1,1,1,0] => [2,1,0,2,1,3,2,5]
  | [3,4,9,3,2,1,0] => [4,3,2,1,0,3,2,1,5,4,3,2,4,3]
  | [3,4,9,3,2,2,1,0] => [3,5]
  | [3,8,8,3,2,1,0] => [3,2,1,0,3,2,1,5,4,3,2,5,4,3,4]
  | [3,8,9,1,1,1,0] => [5,4,3,2,1,0,2,1,5,4,3,2]
  | [3,8,9,3,2,1,0] => [3,2,1,0,3,2,1,5,4,3,2,4,3]
  | [3,8,17,3,2,2,1,0] => [4,3,6,5]
  | [3,10,8,1,1,1,0] => [3,2,1,0,3,2,1,4,3,2,3]
  | [3,10,10,1,1,1,0] => [2,1,0,3,2,1,2,4,3,5,4,5]
  | [3,12,8,3,2,1,0] => [2,1,0,3,2,1,4,3,2,3]
  | [3,12,9,1,0,1,0] => [1,5]
  | [3,12,17,3,2,2,1,0] => [4,6]
  | [3,16,9,1,1,1,0] => [0,5,4,3,2]
  | [3,16,18,3,2,2,1,0] => [5,4,3,4,6,5]
  | [3,18,10,1,1,1,0] => [1,5,4,3,5,4,5]
  | [3,18,18,3,2,2,1,0] => [3,5,4,6]
  | [3,24,16,3,2,2,1,0] => [1,6,5,4,3,5,4,6,5]
  | [3,24,17,3,2,2,1,0] => [6,5,4,3,5,4,6,5]
  | [3,24,18,3,2,2,1,0] => [6,5,4,3,6,5,4,6,5,6]
  | [7,24,66,137,3,12,9,3,2,2,1,0] => [0,4,3,2,5,4,3,5,4,8,7,10,9]
  | [7,24,130,145,3,12,9,3,2,2,1,0] => [0,5,4,3,2,5,4,3,5,4,9,8,7,8,10,9]
  | [7,24,146,145,3,12,9,3,2,2,1,0] => [5,7,9]
  | [7,24,194,129,3,2,6,3,2,2,1,0] => [2,8,10]
  | [7,24,194,129,3,12,9,3,2,2,1,0] => [0,5,4,3,2,5,4,3,5,4,5,10,9,8,7,9,8,10,9]
  | [7,24,194,137,3,2,6,3,2,2,1,0] => [2,8,10]
  | [7,24,194,137,3,12,9,3,2,2,1,0] => [7,6,5,4,3,2,1,0,9,8,7,6,5,4,3,2,1,8,7,6,5,4,3,2,7,6,5,4,3,9,8,7,6,5,4,10,9,8,7,6,5,7,6,8,7,9,8,10]
  | [7,24,194,145,3,12,9,3,2,2,1,0] => [6,5,4,3,2,1,0,8,7,6,5,4,3,2,1,8,7,6,5,4,3,2,8,7,6,5,4,3,9,8,7,6,5,4,10,9,8,7,6,5,7,6,8,7,9,8,10]
  | [7,36,132,146,3,2,6,3,2,2,1,0] => [4,6]
  | [7,36,140,146,3,2,6,3,2,2,1,0] => [4,6]
  | [7,36,196,130,3,2,6,3,2,2,1,0] => [2,4,6,8,10]
  | [7,36,196,134,3,2,6,3,2,2,1,0] => [2,4,6,8,10]
  | [7,36,196,146,3,2,6,3,2,2,1,0] => [4,6]
  | [7,260,140,144,3,2,6,3,2,2,1,0] => [2,1,9,8,7,6,5,4,10,9,8,7,6,5,9,8,7,6,10,9,8,7,9,8,10,9]
  | [7,260,140,145,3,2,6,3,2,2,1,0] => [4,3,2,1,0,6,5,4,3,2,1,3,2,5,4,3,6,5,4,8,7,6,5,8,7,6,10,9,8,7,9,8,10,9]
  | [7,260,140,146,3,2,6,3,2,2,1,0] => [3,2,1,0,1,4,3,2,5,4,3,4,9,8,7,6,8,10,9]
  | [7,260,268,145,3,2,6,3,2,2,1,0] => [9,8,7,6,5,4,3,2,1,0,1,10,9,8,7,6,5,4,3,2,9,8,7,6,5,4,3,5,4,6,8,10]
  | [7,260,268,145,3,12,9,3,2,2,1,0] => [5,7,9]
  | [7,264,146,144,3,2,6,3,2,2,1,0] => [2,1,9,8,7,6,5,4,10,9,8,7,6,5,9,8,7,6,10,9,8,7,10,9,8,10,9,10]
  | [7,264,146,145,3,2,6,3,2,2,1,0] => [4,3,2,1,0,1,4,3,2,6,5,4,3,4,9,8,7,6,8,10,9]
  | [7,264,146,146,3,2,6,3,2,2,1,0] => [3,2,1,0,5,4,3,2,1,3,2,5,4,3,6,5,4,8,7,6,5,8,7,6,10,9,8,7,9,8,10,9]
  | [7,264,274,146,3,2,6,3,2,2,1,0] => [9,8,7,6,5,4,3,2,1,0,1,10,9,8,7,6,5,4,3,2,9,8,7,6,5,4,3,5,4,7,6,9,8,10]
  | [7,280,146,144,3,2,6,3,2,2,1,0] => [2,1,2,9,8,7,6,5,4,10,9,8,7,6,5,9,8,7,6,10,9,8,7,9,8,10,9]
  | [7,280,146,146,3,2,6,3,2,2,1,0] => [1,4,6]
  | [7,280,194,129,3,2,6,3,2,2,1,0] => [10,9,8,7,6,5,4,3,2,1,0,3,2,1,10,9,8,7,6,5,4,3,2,10,9,8,7,6,5,4,3,5,4,6,8,10]
  | [7,280,194,144,3,2,6,3,2,2,1,0] => [2,1,2,9,8,7,6,5,4,10,9,8,7,6,5,9,8,7,6,10,9,8,7,9,8,10,9]
  | [7,280,194,145,3,2,6,3,2,2,1,0] => [10,9,8,7,6,5,4,3,2,1,0,3,2,1,10,9,8,7,6,5,4,3,2,10,9,8,7,6,5,4,3,5,4,6,8,10]
  | [7,280,194,146,3,2,6,3,2,2,1,0] => [2,1,9,8,7,6,5,4,10,9,8,7,6,5,9,8,7,6,10,9,8,7,10,9,8,10,9,10]
  | [7,280,274,146,3,2,6,3,2,2,1,0] => [1,2,4,6,8,10]
  | [7,292,196,130,3,2,6,3,2,2,1,0] => [10,9,8,7,6,5,4,3,2,1,0,3,2,1,10,9,8,7,6,5,4,3,2,10,9,8,7,6,5,4,3,5,4,7,6,9,8,10]
  | [7,292,196,134,3,2,6,3,2,2,1,0] => [4,6]
  | [7,292,196,144,3,2,6,3,2,2,1,0] => [2,1,2,9,8,7,6,5,4,10,9,8,7,6,5,9,8,7,6,10,9,8,7,10,9,8,10,9,10]
  | [7,292,196,145,3,2,6,3,2,2,1,0] => [2,1,9,8,7,6,5,4,10,9,8,7,6,5,9,8,7,6,10,9,8,7,9,8,10,9]
  | [7,292,196,146,3,2,6,3,2,2,1,0] => [10,9,8,7,6,5,4,3,2,1,0,3,2,1,10,9,8,7,6,5,4,3,2,10,9,8,7,6,5,4,3,5,4,7,6,9,8,10]
  | [7,292,268,145,3,2,6,3,2,2,1,0] => [1,2,8,10]
  | [7,292,268,145,3,12,9,3,2,2,1,0] => [5,7,9]
  | [7,384,258,134,3,2,6,3,2,2,1,0] => [10,9,8,7,6,5,4,10,9,8,7,6,5,10,9,8,7,6,10,9,8,7,9,8,10,9]
  | [7,384,258,134,3,12,9,3,2,2,1,0] => [0,8,7,6,5,4,3,2,9,8,7,6,5,4,3,10,9,8,7,6,5,4,8]
  | [7,384,260,137,3,2,6,3,2,2,1,0] => [10,9,8,7,6,5,4,10,9,8,7,6,5,10,9,8,7,6,10,9,8,7,10,9,8,10,9,10]
  | [7,384,260,145,3,12,9,3,2,2,1,0] => [0,8,7,6,5,4,3,2,9,8,7,6,5,4,3,10,9,8,7,6,5,4,7,10,9,8,10]
  | [7,384,264,137,3,12,9,3,2,2,1,0] => [0,9,8,7,6,5,4,3,2,9,8,7,6,5,4,3,10,9,8,7,6,5,4,8,7,9,8,10]
  | [7,384,268,137,3,2,6,3,2,2,1,0] => [2,10,9,8,7,6,5,4,10,9,8,7,6,5,10,9,8,7,6,10,9,8,7,9,8,10,9]
  | [7,384,268,137,3,12,9,3,2,2,1,0] => [7,6,5,4,3,2,1,0,5,4,3,2,1,7,6,5,4,3,2,9,8,7,6,5,4,3,8,7,6,5,4,8,7,6,5,7,6,8,7,10,9,8,10]
  | [7,384,268,145,3,2,6,3,2,2,1,0] => [2,10,9,8,7,6,5,4,10,9,8,7,6,5,10,9,8,7,6,10,9,8,7,9,8,10,9]
  | [7,384,268,145,3,12,9,3,2,2,1,0] => [6,5,4,3,2,1,0,6,5,4,3,2,1,7,6,5,4,3,2,8,7,6,5,4,3,8,7,6,5,4,8,7,6,5,7,6,8,7,10,9,8,10]
  | [7,384,274,146,3,2,6,3,2,2,1,0] => [2,10,9,8,7,6,5,4,10,9,8,7,6,5,10,9,8,7,6,10,9,8,7,10,9,8,10,9,10]
  | [7,384,274,148,3,12,9,3,2,2,1,0] => [2,10,9,8,7,6,5,4,10,9,8,7,6,5,10,9,8,7,6,9,8,7,10,9,8,10,9,10]
  | [7,384,276,145,3,12,9,3,2,2,1,0] => [10,9,8,7,6,5,4,9,8,7,6,5,10,9,8,7,6,10,9,8,7,10,9,8,9,10]
  | [7,388,258,134,3,2,6,3,2,2,1,0] => [4,3,2,1,0,6,5,4,3,2,1,4,3,2,5,4,3,6,5,4,7,6,5,8,7,6,9,8,7,8,10,9]
  | [7,388,260,137,3,2,6,3,2,2,1,0] => [4,3,2,1,0,2,1,4,3,2,6,5,4,3,5,4,10,9,8,7,6,9,8,10,9]
  | [7,388,260,145,3,12,9,3,2,2,1,0] => [1,10,9,8,7,6,5,4,9,8,7,6,5,10,9,8,7,6,10,9,8,7,10,9,8,9,10]
  | [7,388,264,137,3,12,9,3,2,2,1,0] => [1,10,9,8,7,6,5,4,10,9,8,7,6,5,10,9,8,7,6,9,8,7,10,9,8,10,9,10]
  | [7,388,268,137,3,2,6,3,2,2,1,0] => [1,2,8,10]
  | [7,388,268,145,3,2,6,3,2,2,1,0] => [9,8,7,6,5,4,3,2,1,0,1,10,9,8,7,6,5,4,3,2,9,8,7,6,5,4,3,5,4,6,8,10]
  | [7,388,268,145,3,12,9,3,2,2,1,0] => [5,7,9]
  | [7,388,274,146,3,2,6,3,2,2,1,0] => [10,9,8,7,6,5,4,10,9,8,7,6,5,10,9,8,7,6,10,9,8,7,9,8,10,9]
  | [7,388,274,148,3,12,9,3,2,2,1,0] => [2,1,10,9,8,7,6,5,4,10,9,8,7,6,5,10,9,8,7,6,9,8,7,10,9,8,10,9,10]
  | [7,388,276,145,3,12,9,3,2,2,1,0] => [1,10,9,8,7,6,5,4,9,8,7,6,5,10,9,8,7,6,10,9,8,7,10,9,8,9,10]
  | [7,392,258,134,3,2,6,3,2,2,1,0] => [3,2,1,0,2,1,4,3,2,5,4,3,5,4,10,9,8,7,6,9,8,10,9]
  | [7,392,260,137,3,2,6,3,2,2,1,0] => [3,2,1,0,5,4,3,2,1,4,3,2,5,4,3,6,5,4,7,6,5,8,7,6,9,8,7,8,10,9]
  | [7,392,268,137,3,2,6,3,2,2,1,0] => [2,1,2,4,6,8,10]
  | [7,392,268,145,3,2,6,3,2,2,1,0] => [10,9,8,7,6,5,4,10,9,8,7,6,5,10,9,8,7,6,10,9,8,7,10,9,8,10,9,10]
  | [7,392,274,146,3,2,6,3,2,2,1,0] => [9,8,7,6,5,4,3,2,1,0,1,10,9,8,7,6,5,4,3,2,9,8,7,6,5,4,3,5,4,7,6,9,8,10]
  | [15,304,164,162,82,3,2,9,1,1,1,0] => [2,1,0,10,9,8,7,6,5,4,3,2,1,9,8,7,6,5,4,3,2,6,5,4,3,6,5,7,6,8,7,9,10]
  | [15,304,196,138,73,1,6,3,2,2,1,0] => [2,1,3,2,8,10]
  | [15,584,392,268,145,3,2,6,3,2,2,1,0] => [5,7]
  | _ => []

private def normalized (g : List Nat) := relabel (renumber g) g
theorem degrees_length (g : List Nat) : (degrees g).length=g.length := by
  have step (xs : List Nat) (m : Nat) : (bump m xs).length=xs.length := by
    induction xs generalizing m with | nil => rfl | cons a xs ih => simp [bump,ih]
  induction g with | nil => rfl | cons a g ih => simp [degrees,step,ih]

theorem bump_sum (xs : List Nat) (m : Nat) : (bump m xs).sum=xs.sum+countBits xs.length m := by
  induction xs generalizing m with | nil => rfl | cons a xs ih => simp [bump,countBits,ih]; omega

def edges_ : List Nat → Nat
  | [] => 0
  | m::t => countBits t.length m + edges_ t

theorem energy (rows : List Nat) : (degrees rows).sum=2*edges_ rows := by
  induction rows with
  | nil => rfl
  | cons m t ih => simp [degrees,edges_,bump_sum,degrees_length,ih]; omega

theorem count_shift (n a j : Nat) : countBits (j+n) (2^j*a)=countBits n a := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : 2^(j+1)*a=2*(2^j*a) := by rw [pow_succ]; ring
    rw [Nat.succ_add,countBits,e]
    simp [ih]

theorem count_full (d n : Nat) : countBits (d+n) (2^d-1)=d := by
  induction d with
  | zero =>
    have h (t : Nat) : countBits t 0=0 := by induction t with | zero => rfl | succ k ih => simp [countBits,ih]
    simp [h]
  | succ d ih =>
    have hp : 0 < 2^d := Nat.two_pow_pos _
    have split : 2^(d+1)-1=2*(2^d-1)+1 := by rw [pow_succ]; omega
    rw [Nat.succ_add,countBits,split,half_step,ih]
    omega

theorem shifted_length (xs : List Nat) : (shifted xs).length=xs.length := by
  induction xs with | nil => rfl | cons a xs ih => simp [shifted,ih]

theorem edges_attached (xs b : List Nat) : edges_ (attach xs b) =
    xs.length + (xs.map (countBits b.length)).sum + edges_ b := by
  have h (ls : List Nat) : edges_ (shifted ls++b)=(ls.map (countBits b.length)).sum+edges_ b := by
    induction ls with
    | nil => simp [shifted]
    | cons a ls ih => simp [shifted,edges_,shifted_length,count_shift,ih,Nat.add_assoc]
  simp [attach,edges_,shifted_length,count_full,h,Nat.add_assoc]

-- For the last two rows, only an independent five-set can obstruct a pair.
private def tagFive (b : List Nat) (x : Nat) :=
  (x, compat ((inds b).filter fun p => p.2 == 5) x)

private def joined (b : List Nat) (x y : Nat) := attach [min x y, max x y] b

private def pairsFor (b : List Nat) (i : Nat) : List (List Nat) :=
  let u := usable 7 2 b
  let l := (u.filter fun x => countBits b.length x == i).map (tagFive b)
  let r := (u.filter fun y => i ≤ countBits b.length y &&
      2 + i + countBits b.length y + edges_ b ≤ 48).map (tagFive b)
  l.flatMap fun x =>
    (r.filter fun y => x.2 &&& y.2 == 0).map fun y => joined b x.1 y.1

private theorem pairs_mem {b : List Nat} {x y : Nat}
    (hx : x ∈ usable 7 2 b) (hy : y ∈ usable 7 2 b)
    (hl : countBits b.length x ≤ countBits b.length y)
    (size : 2 + countBits b.length x + countBits b.length y + edges_ b ≤ 48)
    (ok : (tagFive b x).2 &&& (tagFive b y).2 = 0) :
    joined b x y ∈ pairsFor b (countBits b.length x) := by
  apply List.mem_flatMap.mpr
  refine ⟨tagFive b x,List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,by simp⟩,rfl⟩,?_⟩
  apply List.mem_map.mpr
  exact ⟨tagFive b y,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨y,List.mem_filter.mpr
    ⟨hy,by simp [hl,size]⟩,rfl⟩,beq_iff_eq.mpr ok⟩,rfl⟩

private theorem make_pair (b cs : List Nat) (h : cs.length = 2)
    (use : ∀ a ∈ cs, a ∈ usable 7 2 b) (ord : cs.Pairwise (· ≤ ·))
    (ok : okContacts 7 (inds b) cs) (low : 40 ≤ edges_ b)
    (bound : edges_ (attach cs b) ≤ 48) :
    ∃ i ≤ 3, attach cs b ∈ pairsFor b i := by
  obtain ⟨x,y,rfl⟩ : ∃ x y, cs = [x,y] := by
    obtain _|⟨x,_|⟨y,_|⟨z,l⟩⟩⟩ := cs <;> simp_all
  rw [edges_attached] at bound
  simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil, Nat.add_zero] at bound
  have le : x ≤ y := (List.pairwise_cons.mp ord).1 y (by simp)
  have safe : (tagFive b x).2 &&& (tagFive b y).2 = 0 := by
    apply (and_mask _ (fun p : Nat × Nat => x &&& p.1 == 0) (fun p => y &&& p.1 == 0)).mpr
    intro p hp a
    obtain ⟨hm,he⟩ := List.mem_filter.mp hp
    have h5 := beq_iff_eq.mp he
    have n := List.all_eq_true.mp ok p hm
    cases e : (y &&& p.1 == 0) <;> simp [a,e,h5] at n ⊢
  rcases le_total (countBits b.length x) (countBits b.length y) with l | l
  · have p := pairs_mem (use x (by simp)) (use y (by simp)) l (by omega) safe
    exact ⟨countBits b.length x,by omega,by simpa only [joined,min_eq_left le,max_eq_right le] using p⟩
  · have p := pairs_mem (use y (by simp)) (use x (by simp)) l (by omega) (by rw [Nat.and_comm]; exact safe)
    exact ⟨countBits b.length y,by omega,by simpa only [joined,min_eq_right le,max_eq_left le] using p⟩
private abbrev Code := List Nat
private abbrev Route := Nat × List Nat

private def verify (book : Nat → Code) (n : Nat) : List Code → List Route → Bool
  | [], _ => true
  | _::_, [] => false
  | g::gs,(i,s)::rs => i < n && relabel s g == book i && verify book n gs rs

private def Covered (book : Nat → Code) (n : Nat) (g : Code) : Prop :=
  ∃ i < n, ∃ s, relabel s g = book i

private theorem verified {book : Nat → Code} {n : Nat} {gs : List Code} {rs : List Route}
    (h : verify book n gs rs) {g : Code} (hg : g ∈ gs) : Covered book n g := by
  induction gs generalizing rs with
  | nil => simp at hg
  | cons a gs ih =>
    cases rs with
    | nil => simp [verify] at h
    | cons r rs =>
      rcases r with ⟨i,s⟩
      simp only [verify,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨i,h.1.1,s,h.1.2⟩
      · exact ih h.2 hg

private theorem get_bits (xs : List Bool) (j : Nat) (hj : j < xs.length) :
    (bits xs).testBit j = xs[j] := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a xs ih =>
    rw [bits,← bit_form]
    cases j with
    | zero => exact Nat.testBit_bit_zero ..
    | succ j => rw [Nat.testBit_bit_succ]; exact ih j (by simpa using hj)

private def above (g : Code) (i j : Nat) :=
  i < j ∧ (g[i]?.getD 0).testBit (j-i-1) = true

private def decode (g : Code) : SimpleGraph (Fin 20) where
  Adj i j := above g i.val j.val ∨ above g j.val i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by intro i; simp [above]⟩

private theorem read_above {V : Type} (D : SimpleGraph V) [DecidableRel D.Adj]
    (vs : List V) (i j : Nat) (hi : i < vs.length) (hj : j < vs.length) :
    above (encode D vs) i j ↔ i < j ∧ D.Adj vs[i] vs[j] := by
  induction vs generalizing i j with
  | nil => simp at hi
  | cons v vs ih =>
    cases j with
    | zero => simp [above]
    | succ j =>
      cases i with
      | zero =>
        simp only [above,encode,List.getElem?_cons_zero,Option.getD_some,Nat.sub_zero,
          Nat.add_sub_cancel, List.getElem_cons_zero,List.getElem_cons_succ]
        rw [get_bits _ j (by simpa using hj),List.getElem_map,decide_eq_true_eq]
      | succ i =>
        simpa [above,encode] using ih i j (by simpa using hi) (by simpa using hj)

private theorem represent {V : Type} [Fintype V] [DecidableEq V]
    (D : SimpleGraph V) [DecidableRel D.Adj] (size : Fintype.card V = 20)
    (vs : List V) (nd : vs.Nodup) (all : vs.toFinset = Finset.univ) :
    Nonempty (decode (encode D vs) ≃g D) := by
  have len : vs.length = 20 := by rw [← List.toFinset_card_of_nodup nd,all,Finset.card_univ,size]
  let f : Fin 20 → V := fun i => vs[i.val]'(by omega)
  have inj : Function.Injective f := by
    intro i j h
    exact Fin.ext (congrArg (@Fin.val vs.length) (nd.get_inj_iff.mp (show vs.get ⟨i.val,by omega⟩ = vs.get ⟨j.val,by omega⟩ from h)))
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simp [size]⟩
  refine ⟨{ toEquiv := Equiv.ofBijective f bij, map_rel_iff' := ?_ }⟩
  intro i j
  change D.Adj (f i) (f j) ↔ above _ i.val j.val ∨ above _ j.val i.val
  rw [read_above D vs _ _ (by omega) (by omega),read_above D vs _ _ (by omega) (by omega)]
  change D.Adj (f i) (f j) ↔ i.val < j.val ∧ D.Adj (f i) (f j) ∨ j.val < i.val ∧ D.Adj (f j) (f i)
  constructor
  · intro h
    rcases lt_trichotomy i.val j.val with lt|eq|gt
    · exact Or.inl ⟨lt,h⟩
    · exact (h.ne (congrArg f (Fin.ext eq))).elim
    · exact Or.inr ⟨gt,h.symm⟩
  · exact fun h => h.elim And.right (fun t => t.2.symm)
private def core0 : Code := [61440,2185,8736,2185,546,278,71,272,68,98,38,6,6,0,0,0,0]
private def core1 : Code := [33160,8484,10497,2816,3,680,680,368,116,21,5,1,0,0,0,1,0]
private def core2 : Code := [57600,18976,4768,6676,2693,184,184,134,37,4,32,8,1,1,0,0,0]
private def core3 : Code := [49920,21536,5408,4745,1672,1417,312,131,130,6,12,4,1,0,0,0,0]
private def core4 : Code := [960,20993,5632,7202,3338,180,172,120,40,10,48,8,8,0,0,0,0]
private def core5 : Code := [15,6168,10624,6184,1416,1124,556,60,35,10,16,8,2,4,1,0,0]
private def core6 : Code := [15,6168,11008,6240,1292,1066,554,84,37,12,5,8,4,4,1,0,0]
private def cores : List Code := [core0,core1,core2,core3,core4,core5,core6]
private def at17 (i : Nat) : Code := cores[i]?.getD []
private def root0 : Code := [15,560,388,274,146,3,2,6,3,2,2,1,0]
private def root1 : Code := [7,24,130,145,3,2,6,3,2,2,1,0]
private def root2 : Code := [7,24,146,145,3,2,6,3,2,2,1,0]
private def root3 : Code := [7,24,194,145,3,2,6,3,2,2,1,0]
private def root4 : Code := [7,280,146,145,3,2,6,3,2,2,1,0]
private def root5 : Code := [7,280,194,137,3,2,6,3,2,2,1,0]
private def root6 : Code := [7,24,98,137,3,12,9,3,2,2,1,0]
private def root7 : Code := [7,132,268,137,3,12,9,3,2,2,1,0]
private def root8 : Code := [7,196,268,137,3,12,9,3,2,2,1,0]
private def root9 : Code := [7,388,258,134,3,12,9,3,2,2,1,0]
private def root10 : Code := [7,388,268,137,3,12,9,3,2,2,1,0]
private def root11 : Code := [15,296,196,140,73,1,6,3,2,2,1,0]
private def root12 : Code := [15,352,196,146,82,3,10,10,1,0,1,0]
private def small : List Code := [root1,root2,root3,root4,root5,root6,root7,root8,root9,root10,root11,root12]
set_option maxRecDepth 12000 in
private def page0 : List Code := [(3::3338::65536::core0),(3::9746::32768::core0),(3::8192::50308::core0),(3::4096::25352::core0),(3::512::34916::core0),(3::256::69736::core0),(3::32::17480::core0),(3::32::17484::core0),(3::32::17482::core0),(3::16::34960::core0),(3::16::34964::core0),(3::16::34962::core0),(3::2::122880::core0),(3::3074::98304::core0),(3::3586::98304::core0),(3::3330::98304::core0),(3::3090::98304::core0),(3::1554::98304::core0),(3::3082::98304::core0),(3::9218::49152::core0),(3::9730::49152::core0),(3::9282::49152::core0),(3::9250::49152::core0),(3::8290::49152::core0),(3::9234::49152::core0),(3::35080::69632::core0),(3::3336::69632::core0),(3::6150::12288::core0),(3::3082::67584::core0),(3::17936::34816::core0),(3::9744::34816::core0),(3::4296::16640::core0)]
set_option maxRecDepth 12000 in
private def page1 : List Code := [(3::6274::8448::core0),(3::8704::34884::core0),(3::2560::2148::core0),(3::1536::100416::core0),(3::1536::34912::core0),(3::8400::32896::core0),(3::9234::32896::core0),(3::8274::32896::core0),(3::12354::16512::core0),(3::4352::4200::core0),(3::2304::77856::core0),(3::2304::69672::core0),(3::768::2148::core0),(3::34960::65552::core0),(3::3082::65552::core0),(3::34960::32784::core0),(3::2192::8208::core0),(3::16416::17480::core0),(3::2200::8208::core0),(3::2196::8208::core0),(3::2194::8208::core0),(3::2182::8208::core0),(3::8224::17480::core0),(3::8224::50180::core0),(3::8224::17476::core0),(3::4128::17416::core0),(3::4128::17928::core0),(3::4128::17672::core0),(3::4128::17160::core0),(3::4128::17480::core0),(3::4128::17420::core0),(3::4128::17418::core0)]
set_option maxRecDepth 12000 in
private def page2 : List Code := [(3::1056::17480::core0),(3::1056::1100::core0),(3::544::17480::core0),(3::544::1100::core0),(3::144::144::core0),(3::288::65608::core0),(3::288::16456::core0),(3::288::81992::core0),(3::288::4168::core0),(3::288::69704::core0),(3::288::1096::core0),(3::288::17480::core0),(3::208::144::core0),(3::288::65640::core0),(3::288::4200::core0),(3::152::144::core0),(3::288::16460::core0),(3::288::1100::core0),(3::216::144::core0),(3::148::144::core0),(3::288::65610::core0),(3::288::16458::core0),(3::288::4170::core0),(3::288::1098::core0),(3::146::144::core0),(3::288::4169::core0),(3::288::1097::core0),(3::210::144::core0),(3::154::144::core0),(3::150::144::core0),(3::96::17480::core0),(3::96::17666::core0)]
set_option maxRecDepth 12000 in
private def page3 : List Code := [(3::96::17418::core0),(3::69920::65544::core0),(3::4384::16392::core0),(3::32784::34960::core0),(3::4392::16392::core0),(3::4388::16392::core0),(3::4130::16392::core0),(3::12322::16392::core0),(3::4386::16392::core0),(3::4194::16392::core0),(3::4138::16392::core0),(3::4134::16392::core0),(3::16400::34960::core0),(3::6150::8200::core0),(3::8208::34960::core0),(3::8208::34948::core0),(3::8208::33924::core0),(3::2064::34960::core0),(3::2064::2194::core0),(3::1040::34960::core0),(3::1040::100354::core0),(3::1040::34834::core0),(3::528::34960::core0),(3::528::34852::core0),(3::528::34836::core0),(3::144::32912::core0),(3::144::8336::core0),(3::144::41104::core0),(3::144::2192::core0),(3::144::34960::core0),(3::144::656::core0),(3::144::8848::core0)]
set_option maxRecDepth 12000 in
private def page4 : List Code := [(3::144::400::core0),(3::144::8592::core0),(3::144::912::core0),(3::144::148::core0),(3::144::32916::core0),(3::144::8340::core0),(3::144::2196::core0),(3::144::660::core0),(3::144::146::core0),(3::144::32914::core0),(3::144::2194::core0),(3::144::402::core0),(3::144::145::core0),(3::144::2193::core0),(3::144::657::core0),(3::144::401::core0),(3::144::149::core0),(3::144::147::core0),(3::80::34960::core0),(3::80::1410::core0),(3::40::17480::core0),(3::24::34960::core0),(3::24::69890::core0),(3::24::2194::core0),(3::20::34960::core0),(3::20::2196::core0),(3::8194::57344::core0),(3::8194::122880::core0),(3::8194::57472::core0),(3::8194::57348::core0),(3::8194::49284::core0),(3::4098::90112::core0)]
set_option maxRecDepth 12000 in
private def page5 : List Code := [(3::4098::122880::core0),(3::4098::90368::core0),(3::4098::90120::core0),(3::4098::24840::core0),(3::514::122880::core0),(3::258::122880::core0),(3::34::122880::core0),(3::34::17480::core0),(3::18::122880::core0),(3::18::34960::core0),(3::9218::114688::core0),(3::3074::114688::core0),(3::1538::114688::core0),(3::1282::114688::core0),(3::1090::114688::core0),(3::1058::114688::core0),(3::1042::114688::core0),(3::1034::114688::core0),(3::6146::106496::core0),(3::3074::106496::core0),(3::2562::106496::core0),(3::2306::106496::core0),(3::2178::106496::core0),(3::2066::106496::core0),(3::2058::106496::core0),(3::2054::106496::core0),(3::2312::77824::core0),(3::6146::77824::core0),(3::1552::100352::core0),(3::3074::100352::core0),(3::6146::73984::core0),(3::12290::24832::core0)]
set_option maxRecDepth 12000 in
private def page6 : List Code := [(3::4226::24832::core0),(3::6152::69888::core0),(3::2312::69888::core0),(3::17920::34880::core0),(3::6272::8960::core0),(3::9218::49280::core0),(3::8258::49280::core0),(3::8210::41088::core0),(3::12290::24704::core0),(3::9232::34944::core0),(3::8272::34944::core0),(3::8272::33920::core0),(3::35072::69664::core0),(3::12352::17536::core0),(3::4228::8832::core0),(3::1792::2144::core0),(3::3074::98320::core0),(3::2192::73744::core0),(3::6146::73744::core0),(3::2178::73744::core0),(3::2058::73744::core0),(3::2192::40976::core0),(3::34824::69648::core0),(3::3080::69648::core0),(3::2192::12304::core0),(3::34832::67600::core0),(3::34832::34832::core0),(3::3088::34832::core0),(3::1552::34832::core0),(3::12320::17416::core0),(3::2192::8720::core0),(3::2180::8720::core0)]
set_option maxRecDepth 12000 in
private def page7 : List Code := [(3::2192::8464::core0),(3::2178::8464::core0),(3::2184::4368::core0),(3::65824::65608::core0),(3::32912::32912::core0),(3::8336::32912::core0),(3::2192::32912::core0),(3::208::32912::core0),(3::152::32912::core0),(3::148::32912::core0),(3::8210::32912::core0),(3::146::32912::core0),(3::16672::65608::core0),(3::16672::16456::core0),(3::8336::8336::core0),(3::2192::8336::core0),(3::208::8336::core0),(3::152::8336::core0),(3::148::8336::core0),(3::146::8336::core0),(3::4384::81928::core0),(3::4384::24584::core0),(3::4384::17416::core0),(3::4384::16904::core0),(3::4384::16648::core0),(3::4384::65608::core0),(3::4384::16456::core0),(3::4384::4168::core0),(3::2192::2192::core0),(3::208::2192::core0),(3::4384::16396::core0),(3::152::2192::core0)]
set_option maxRecDepth 12000 in
private def page8 : List Code := [(3::4384::16394::core0),(3::2068::2192::core0),(3::148::2192::core0),(3::146::2192::core0),(3::1312::65608::core0),(3::1312::16456::core0),(3::1312::4168::core0),(3::1312::1096::core0),(3::208::656::core0),(3::152::656::core0),(3::1312::65602::core0),(3::148::656::core0),(3::146::656::core0),(3::800::65608::core0),(3::800::16456::core0),(3::800::4168::core0),(3::800::1096::core0),(3::208::400::core0),(3::200::400::core0),(3::152::400::core0),(3::148::400::core0),(3::146::400::core0),(3::2192::8240::core0),(3::2564::8240::core0),(3::2068::8240::core0),(3::2054::8240::core0),(3::8288::17410::core0),(3::4192::17416::core0),(3::4130::81928::core0),(3::6146::73736::core0),(3::12290::24584::core0),(3::4130::24584::core0)]
set_option maxRecDepth 12000 in
private def page9 : List Code := [(3::4102::24584::core0),(3::4136::17416::core0),(3::4132::17416::core0),(3::4130::17416::core0),(3::4132::16904::core0),(3::4130::16904::core0),(3::17424::34818::core0),(3::6148::8712::core0),(3::4136::16648::core0),(3::4130::16648::core0),(3::296::65608::core0),(3::292::65608::core0),(3::290::65608::core0),(3::296::16456::core0),(3::292::16456::core0),(3::4130::16456::core0),(3::290::16456::core0),(3::296::4168::core0),(3::292::4168::core0),(3::290::4168::core0),(3::2192::8212::core0),(3::1064::1096::core0),(3::296::1096::core0),(3::292::1096::core0),(3::290::1096::core0),(3::2308::4136::core0),(3::208::148::core0),(3::208::386::core0),(3::208::146::core0),(3::208::145::core0),(3::532::2068::core0),(3::152::148::core0)]
set_option maxRecDepth 12000 in
private def page10 : List Code := [(3::148::148::core0),(3::146::148::core0),(3::4130::16396::core0),(3::1048::2066::core0),(3::152::274::core0),(3::152::146::core0),(3::152::145::core0),(3::88::146::core0),(3::88::266::core0),(3::88::259::core0),(3::1034::65546::core0),(3::74::266::core0),(3::146::145::core0),(3::65930::65536::core1),(3::1928::16384::core1),(3::5520::4096::core1),(3::2048::10818::core1),(3::512::59393::core1),(3::128::87056::core1),(3::32::99::core1),(3::32::107::core1),(3::16::45060::core1),(3::16::45076::core1),(3::16::45061::core1),(3::4::33936::core1),(3::4::33940::core1),(3::65928::81920::core1),(3::1416::81920::core1),(3::65922::69632::core1),(3::4496::36864::core1),(3::1920::20480::core1),(3::1424::20480::core1)]
set_option maxRecDepth 12000 in
private def page11 : List Code := [(3::400::12288::core1),(3::4496::12288::core1),(3::1424::12288::core1),(3::912::12288::core1),(3::848::12288::core1),(3::464::12288::core1),(3::402::12288::core1),(3::17540::66560::core1),(3::1672::17408::core1),(3::17540::17408::core1),(3::1164::17408::core1),(3::5264::5120::core1),(3::5252::5120::core1),(3::86018::65792::core1),(3::69762::65792::core1),(3::65922::65792::core1),(3::1536::49153::core1),(3::1536::57345::core1),(3::1536::53249::core1),(3::1536::51201::core1),(3::1536::50177::core1),(3::1536::21505::core1),(3::2384::8256::core1),(3::1152::87040::core1),(3::1152::21536::core1),(3::640::51201::core1),(3::384::94208::core1),(3::384::86032::core1),(3::194::65552::core1),(3::450::65552::core1),(3::210::65552::core1),(3::394::65552::core1)]
set_option maxRecDepth 12000 in
private def page12 : List Code := [(3::202::65552::core1),(3::198::65552::core1),(3::204::16400::core1),(3::198::16400::core1),(3::4496::4112::core1),(3::198::4112::core1),(3::2080::8258::core1),(3::2080::10306::core1),(3::2080::8770::core1),(3::2080::8262::core1),(3::134::1040::core1),(3::2080::8259::core1),(3::2080::2115::core1),(3::198::1040::core1),(3::150::1040::core1),(3::142::1040::core1),(3::198::272::core1),(3::90120::65544::core1),(3::81930::65544::core1),(3::65674::65544::core1),(3::32784::45060::core1),(3::1672::16392::core1),(3::4112::4100::core1),(3::4112::36868::core1),(3::4112::12292::core1),(3::4112::45060::core1),(3::4112::5124::core1),(3::4112::37892::core1),(3::4112::4356::core1),(3::4112::5380::core1),(3::4112::4132::core1),(3::4112::5156::core1)]
set_option maxRecDepth 12000 in
private def page13 : List Code := [(3::4112::4388::core1),(3::4112::4116::core1),(3::4112::36884::core1),(3::4112::12308::core1),(3::4112::5140::core1),(3::4112::4372::core1),(3::4112::4102::core1),(3::4112::12294::core1),(3::4112::4358::core1),(3::4112::4134::core1),(3::4112::4101::core1),(3::4112::36869::core1),(3::4112::12293::core1),(3::4112::5125::core1),(3::4112::4133::core1),(3::4112::4103::core1),(3::2064::45060::core1),(3::2064::8770::core1),(3::1040::45060::core1),(3::1040::12293::core1),(3::528::45060::core1),(3::528::57345::core1),(3::528::45057::core1),(3::272::12292::core1),(3::272::45060::core1),(3::272::12308::core1),(3::272::12290::core1),(3::272::77826::core1),(3::272::28674::core1),(3::272::12294::core1),(3::272::12293::core1),(3::272::12291::core1)]
set_option maxRecDepth 12000 in
private def page14 : List Code := [(3::144::45060::core1),(3::144::12308::core1),(3::80::41488::core1),(3::80::45060::core1),(3::80::40980::core1),(3::48::45060::core1),(3::48::99::core1),(3::67840::65538::core1),(3::67872::65538::core1),(3::67848::65538::core1),(3::67842::65538::core1),(3::65802::65538::core1),(3::32772::33936::core1),(3::2336::8194::core1),(3::16388::33936::core1),(3::2848::8194::core1),(3::2320::8194::core1),(3::2832::8194::core1),(3::2384::8194::core1),(3::2352::8194::core1),(3::2344::8194::core1),(3::2322::8194::core1),(3::8196::33936::core1),(3::4100::33936::core1),(3::1028::33936::core1),(3::516::33936::core1),(3::516::51201::core1),(3::132::33808::core1),(3::132::50192::core1),(3::132::37904::core1),(3::132::21520::core1),(3::132::33936::core1)]
set_option maxRecDepth 12000 in
private def page15 : List Code := [(3::132::33812::core1),(3::68::35344::core1),(3::68::32912::core1),(3::68::34960::core1),(3::68::33936::core1),(3::68::33424::core1),(3::68::32916::core1),(3::20::33936::core1),(3::20::45060::core1),(3::20::36884::core1),(3::20::33812::core1),(3::12::33936::core1),(3::12::83976::core1),(3::6::66320::core1),(3::392::90112::core1),(3::65920::86016::core1),(3::1408::86016::core1),(3::400::77824::core1),(3::386::77824::core1),(3::400::45056::core1),(3::592::45056::core1),(3::400::28672::core1),(3::1160::82944::core1),(3::1156::50176::core1),(3::1664::21504::core1),(3::1168::21504::core1),(3::1156::21504::core1),(3::98306::66304::core1),(3::81922::66304::core1),(3::73730::66304::core1),(3::69634::66304::core1),(3::67586::66304::core1)]
set_option maxRecDepth 12000 in
private def page16 : List Code := [(3::65794::66304::core1),(3::65666::66304::core1),(3::65546::66304::core1),(3::2816::73730::core1),(3::2816::10242::core1),(3::17536::17440::core1),(3::2128::8768::core1),(3::5248::5152::core1),(3::1664::49153::core1),(3::392::81936::core1),(3::200::81936::core1),(3::194::81936::core1),(3::196::49168::core1),(3::386::69648::core1),(3::194::69648::core1),(3::196::36880::core1),(3::400::12304::core1),(3::16516::66576::core1),(3::194::66576::core1),(3::138::66576::core1),(3::134::66576::core1),(3::16516::33808::core1),(3::4228::33808::core1),(3::1156::33808::core1),(3::644::33808::core1),(3::196::33808::core1),(3::148::33808::core1),(3::140::33808::core1),(3::134::33808::core1),(3::16516::17424::core1),(3::140::17424::core1),(3::134::17424::core1)]
set_option maxRecDepth 12000 in
private def page17 : List Code := [(3::4240::5136::core1),(3::10272::8258::core1),(3::4228::5136::core1),(3::134::5136::core1),(3::65666::65808::core1),(3::16514::65808::core1),(3::4226::65808::core1),(3::386::65808::core1),(3::194::65808::core1),(3::146::65808::core1),(3::138::65808::core1),(3::134::65808::core1),(3::2592::8258::core1),(3::134::1296::core1),(3::1568::49153::core1),(3::1568::24577::core1),(3::1568::20481::core1),(3::1568::18433::core1),(3::1568::17409::core1),(3::1568::16417::core1),(3::1568::16393::core1),(3::1568::16387::core1),(3::70::784::core1),(3::81928::81928::core1),(3::65672::81928::core1),(3::1160::81928::core1),(3::73736::67592::core1),(3::24584::67592::core1),(3::10248::67592::core1),(3::8712::67592::core1),(3::8264::67592::core1),(3::8232::67592::core1)]
set_option maxRecDepth 12000 in
private def page18 : List Code := [(3::8204::67592::core1),(3::65546::67592::core1),(3::8202::67592::core1),(3::24584::18440::core1),(3::10248::18440::core1),(3::8712::18440::core1),(3::2568::18440::core1),(3::1544::18440::core1),(3::776::18440::core1),(3::648::18440::core1),(3::8264::18440::core1),(3::2120::18440::core1),(3::584::18440::core1),(3::8232::18440::core1),(3::552::18440::core1),(3::8204::18440::core1),(3::524::18440::core1),(3::8202::18440::core1),(3::65546::66056::core1),(3::5136::5124::core1),(3::5136::4356::core1),(3::5136::4132::core1),(3::5136::4116::core1),(3::5136::4102::core1),(3::5136::4101::core1),(3::81922::65800::core1),(3::65666::65800::core1),(3::1552::49153::core1),(3::4368::4356::core1),(3::4368::4132::core1),(3::4368::4116::core1),(3::4368::12290::core1)]
set_option maxRecDepth 12000 in
private def page19 : List Code := [(3::4368::4102::core1),(3::4368::4101::core1),(3::2320::73730::core1),(3::2320::24578::core1),(3::2320::12290::core1),(3::2320::10242::core1),(3::2320::8706::core1),(3::2320::8258::core1),(3::2320::8198::core1),(3::2320::8195::core1),(3::1296::12290::core1),(3::784::12290::core1),(3::784::12289::core1),(3::4240::4132::core1),(3::4240::4116::core1),(3::4240::4102::core1),(3::4240::4101::core1),(3::400::12290::core1),(3::400::12289::core1),(3::336::12290::core1),(3::194::65560::core1),(3::138::65560::core1),(3::4144::4116::core1),(3::4144::4102::core1),(3::4144::4101::core1),(3::2096::8258::core1),(3::134::1048::core1),(3::1072::16417::core1),(3::70::536::core1),(3::304::12290::core1),(3::2306::73730::core1),(3::65794::69634::core1)]
set_option maxRecDepth 12000 in
private def page20 : List Code := [(3::274::12290::core1),(3::65794::65794::core1),(3::65546::65546::core1),(3::4116::4102::core1),(3::4116::4101::core1),(3::4114::4102::core1),(3::8::38144::core2),(3::4::75904::core2),(3::2::115200::core2),(3::50::98304::core2),(3::546::81920::core2),(3::38::81920::core2),(3::84::73728::core2),(3::22::73728::core2),(3::168::20480::core2),(3::68::10240::core2),(3::20480::32802::core2),(3::20480::16418::core2),(3::8260::10240::core2),(3::580::10240::core2),(3::196::10240::core2),(3::84::10240::core2),(3::76::10240::core2),(3::70::10240::core2),(3::136::5120::core2),(3::10240::65604::core2),(3::10240::8260::core2),(3::1160::5120::core2),(3::392::5120::core2),(3::200::5120::core2),(3::168::5120::core2),(3::140::5120::core2)]
set_option maxRecDepth 12000 in
private def page21 : List Code := [(3::138::5120::core2),(3::200::3072::core2),(3::196::3072::core2),(3::274::33280::core2),(3::770::16896::core2),(3::1064::4352::core2),(3::52::65664::core2),(3::192::3080::core2),(3::196::2064::core2),(3::1032::5376::core2),(3::1032::4353::core2),(3::136::37888::core2),(3::136::21504::core2),(3::136::7168::core2),(3::136::5376::core2),(3::136::5128::core2),(3::136::5122::core2),(3::136::5121::core2),(3::20736::32770::core2),(3::68::75776::core2),(3::68::11264::core2),(3::68::10752::core2),(3::68::10368::core2),(3::68::10256::core2),(3::68::10244::core2),(3::68::10241::core2),(3::36::67712::core2),(3::20::73856::core2),(3::514::82432::core2),(3::514::16900::core2),(3::258::49664::core2),(3::34::114688::core2)]
set_option maxRecDepth 12000 in
private def page22 : List Code := [(3::18::98816::core2),(3::8::43264::core3),(3::2::99840::core3),(3::100::81920::core3),(3::70::81920::core3),(3::88::73728::core3),(3::36::20480::core3),(3::16420::20480::core3),(3::4132::20480::core3),(3::2084::20480::core3),(3::1060::20480::core3),(3::164::20480::core3),(3::100::20480::core3),(3::44::20480::core3),(3::38::20480::core3),(3::642::66560::core3),(3::386::33792::core3),(3::2120::8448::core3),(3::2056::10496::core3),(3::2056::8449::core3),(3::136::35072::core3),(3::24::75776::core3),(3::24::43008::core3),(3::24::10496::core3),(3::24::10368::core3),(3::24::10256::core3),(3::24::10242::core3),(3::24::10241::core3),(3::514::67072::core3),(3::130::99328::core3),(3::8::45058::core4),(3::2::1920::core4)]
set_option maxRecDepth 12000 in
private def page23 : List Code := [(3::276::81920::core4),(3::400::20480::core4),(3::328::12288::core4),(3::148::16896::core4),(3::146::16896::core4),(3::130::1536::core4),(3::3072::65601::core4),(3::3072::32833::core4),(3::3072::8257::core4),(3::3072::2113::core4),(3::194::1536::core4),(3::146::1536::core4),(3::138::1536::core4),(3::134::1536::core4),(3::194::1152::core4),(3::96::10496::core4),(3::24580::65540::core4),(3::8212::65540::core4),(3::4104::36866::core4),(3::264::45056::core4),(3::40::41216::core4),(3::40::40962::core4),(3::130::17920::core4),(3::130::5632::core4),(3::130::1792::core4),(3::130::1664::core4),(3::130::1552::core4),(3::130::1540::core4),(3::130::1538::core4),(3::384::5120::core5),(3::640::1536::core5),(3::1152::4352::core6)]
private def pages : List (List Code) := [page0,page1,page2,page3,page4,page5,page6,page7,page8,page9,page10,page11,page12,page13,page14,page15,page16,page17,page18,page19,page20,page21,page22,page23]
private def at20 (i : Nat) : Code := ((pages[i/32]?.getD [])[i%32]?).getD []
private def r0 : List Route := []
set_option maxRecDepth 12000 in
private def r1 : List Route := [(0,[4,3,2,1,6,5,4,3,2,11,10,9,8,7,6,5,4,3,13,12,11,10,9,8,7,6,5,4,9,8,7,6,5,12,11,10,9,8,7,6,13,12,11,10,9,8,7,12,11,10,9,8,12,11,10,9,15,14,13,12,11,10,14,13,12,11,15,14,13,12,14,13,14]),(0,[5,4,3,2,1,9,8,7,6,5,4,3,2,14,13,12,11,10,9,8,7,6,5,4,3,15,14,13,12,11,10,9,8,7,6,5,4,12,11,10,9,8,7,6,5,11,10,9,8,7,6,14,13,12,11,10,9,8,7,13,12,11,10,9,8,12,11,10,9,15,14,13,12,11,10,14,13,12,11,15,14,13,12,15,14,15]),(0,[9,8,7,6,5,4,3,2,1,6,5,4,3,2,15,14,13,12,11,10,9,8,7,6,5,4,3,15,14,13,12,11,10,9,8,7,6,5,4,11,10,9,8,7,6,5,14,13,12,11,10,9,8,7,6,12,11,10,9,8,7,13,12,11,10,9,8,14,13,12,11,10,9,14,13,12,11,10,15,14,13,12,11,15,14,13,12,13,14,15]),(0,[6,5,4,3,2,1,5,4,3,2,13,12,11,10,9,8,7,6,5,4,3,12,11,10,9,8,7,6,5,4,10,9,8,7,6,5,13,12,11,10,9,8,7,6,13,12,11,10,9,8,7,12,11,10,9,8,14,13,12,11,10,9,14,13,12,11,10,15,14,13,12,11,15,14,13,12,15,14,13,15,14,15])]
set_option maxRecDepth 12000 in
private def r2 : List Route := [(0,[13,12,11,10,9,8,7,6,5,4,3,2,1,0,1,8,7,6,5,4,3,9,8,7,6,5,4,8,7,6,5,9,8,7,6,9,8,7,9,8,14,13,12,11,10,9,11,10,14,13,12,11,12,14,13,14,15]),(1,[13,12,11,10,9,8,7,6,5,4,3,2,1,0,8,7,6,5,4,3,2,6,5,4,3,4,10,9,8,7,6,5,14,13,12,11,10,9,8,7,6,8,7,12,11,10,9,8,13,12,11,10,9,13,12,11,13,12,13,14]),(2,[13,12,11,10,9,8,7,6,5,4,3,2,1,5,4,3,2,10,9,8,7,6,5,4,3,14,13,12,11,10,9,8,7,6,5,4,14,13,12,11,10,9,8,7,6,5,12,11,10,9,8,7,6,15,14,13,12,11,10,9,8,7,11,10,9,8,11,10,9,13,12,11,10,14,13,12,11,14,13,12,15,14,13,15]),(2,[13,12,11,10,9,8,7,6,5,4,3,2,1,0,8,7,6,5,4,3,2,14,13,12,11,10,9,8,7,6,5,4,3,11,10,9,8,7,6,5,4,9,8,7,6,5,10,9,8,7,6,8,7,14,13,12,11,10,9,8,13,12,11,10,9,12,11,10,12,11,13,12,14,15]),(1,[6,5,4,3,2,1,0,13,12,11,10,9,8,7,6,5,4,3,2,1,2,12,11,10,9,8,7,6,5,4,11,10,9,8,7,6,5,13,12,11,10,9,8,7,6,15,14,13,12,11,10,9,8,7,10,9,8,13,12,11,10,9,14,13,12,11,10,13,12,11,13,12,13,14]),(1,[4,3,2,1,0,11,10,9,8,7,6,5,4,3,2,1,4,3,7,6,5,4,9,8,7,6,5,14,13,12,11,10,9,8,7,6,14,13,12,11,10,9,8,7,10,9,8,11,10,9,14,13,12,11,10,12,11,15,14,13,12,15,14,13,15]),(0,[4,3,2,1,0,3,2,1,10,9,8,7,6,5,4,3,12,11,10,9,8,7,6,5,4,15,14,13,12,11,10,9,8,7,6,5,13,12,11,10,9,8,7,6,14,13,12,11,10,9,8,7,9,8,14,13,12,11,10,9,15,14,13,12,11,10,15,14,13,12,11,14,13,15,14,15]),(2,[4,3,2,1,0,11,10,9,8,7,6,5,4,3,2,1,14,13,12,11,10,9,8,7,6,5,4,3,10,9,8,7,6,5,4,12,11,10,9,8,7,6,5,15,14,13,12,11,10,9,8,7,6,13,12,11,10,9,8,7,11,10,9,10,15,14,13,12,11,12,15,14,13,15,14]),(3,[4,3,2,1,0,12,11,10,9,8,7,6,5,4,3,2,13,12,11,10,9,8,7,6,5,4,3,15,14,13,12,11,10,9,8,7,6,5,4,12,11,10,9,8,7,6,5,12,11,10,9,8,7,6,15,14,13,12,11,10,9,8,11,10,9,12,11,10,14,13,12,11,13,12,15,14,13,14,15]),(0,[4,3,2,1,0,3,2,12,11,10,9,8,7,6,5,4,3,12,11,10,9,8,7,6,5,4,6,5,13,12,11,10,9,8,7,6,13,12,11,10,9,8,7,15,14,13,12,11,10,9,8,14,13,12,11,10,15,14,13,12,11,15,14,13,12,14,15]),(2,[4,3,2,1,0,10,9,8,7,6,5,4,3,2,10,9,8,7,6,5,4,3,14,13,12,11,10,9,8,7,6,5,4,15,14,13,12,11,10,9,8,7,6,5,13,12,11,10,9,8,7,6,13,12,11,10,9,8,13,12,11,10,9,15,14,13,12,11,10,11,15,14,13,12,13,15,14,15]),(4,[11,10,9,8,7,6,5,4,3,2,1,7,6,5,4,3,2,11,10,9,8,7,6,5,4,3,9,8,7,6,5,4,9,8,7,6,5,15,14,13,12,11,10,9,8,7,6,7,12,11,15,14,13,12,15,14]),(0,[13,12,11,10,9,8,7,6,5,4,3,2,1,0,4,3,2,9,8,7,6,5,4,3,8,7,6,5,4,7,6,9,8,7,9,8,9,14,13,12,11,10,11,14,13,12,14]),(2,[13,12,11,10,9,8,7,6,5,4,3,2,1,0,7,6,5,4,3,2,1,10,9,8,7,6,5,4,3,13,12,11,10,9,8,7,6,5,4,10,9,8,7,6,5,10,9,8,7,6,14,13,12,11,10,9,8,7,9,8,15,14,13,12,11,10,9,12,11,12,13,14]),(3,[13,12,11,10,9,8,7,6,5,4,3,2,1,0,9,8,7,6,5,4,3,2,6,5,4,3,7,6,5,4,14,13,12,11,10,9,8,7,6,5,14,13,12,11,10,9,8,7,6,8,7,12,11,10,9,8,15,14,13,12,11,10,9,15,14,13,12,11,10,14,13,12,11,13,12,14,13,15]),(1,[4,3,2,1,13,12,11,10,9,8,7,6,5,4,3,2,11,10,9,8,7,6,5,4,3,11,10,9,8,7,6,5,14,13,12,11,10,9,8,7,6,11,10,9,8,7,8,9,11,10,13,12,11,14,13,12,14,13,15,14,15]),(2,[4,3,2,1,13,12,11,10,9,8,7,6,5,4,3,2,14,13,12,11,10,9,8,7,6,5,4,3,11,10,9,8,7,6,5,4,11,10,9,8,7,6,5,14,13,12,11,10,9,8,7,6,10,9,8,7,15,14,13,12,11,10,9,8,10,9,14,13,12,11,10,14,13,12,11,15,14,13,12,15,14,13,15,14,15])]
private def r3 : List Route := [(3,[4,3,2,1,11,10,9,8,7,6,5,4,3,2,11,10,9,8,7,6,5,4,3,10,9,8,7,6,5,4,15,14,13,12,11,10,9,8,7,6,5,15,14,13,12,11,10,9,8,7,6,10,9,8,7,13,12,11,10,9,8,11,10,9,10,14,13,12,11,13,12,15,14,13,15,14]),(3,[4,3,2,1,11,10,9,8,7,6,5,4,3,2,11,10,9,8,7,6,5,4,3,10,9,8,7,6,5,4,14,13,12,11,10,9,8,7,6,5,15,14,13,12,11,10,9,8,7,6,10,9,8,7,13,12,11,10,9,8,9,11,10,15,14,13,12,11,14,13,12,15,14,13,15,14,15])]
private def r4 : List Route := []
private def r5 : List Route := []
private def r6 : List Route := []
set_option maxRecDepth 12000 in
private def r7 : List Route := [(1,[2,1,0,1,7,6,5,4,3,2,8,7,6,5,4,3,8,7,13,12,11,10,9,8,14,13,12,11,10,9,14,13,12,11,10,14,13,12,11,14,13,12,14,13,15,14,15]),(4,[7,6,5,4,3,2,1,0,14,13,12,11,10,9,8,7,6,5,4,3,10,9,8,7,6,5,4,11,10,9,8,7,6,5,14,13,12,11,10,9,8,7,6,9,8,7,12,11,10,9,8,15,14,13,12,11,10,9,14,13,12,11,10,12,11,13,12,14,13,14,15]),(4,[8,7,6,5,4,3,2,1,0,3,2,1,15,14,13,12,11,10,9,8,7,6,5,4,3,13,12,11,10,9,8,7,6,5,4,9,8,7,6,5,13,12,11,10,9,8,7,6,10,9,8,7,12,11,10,9,8,12,11,10,9,13,12,11,10,13,12,11,12,14]),(5,[1,3,9,8,7,6,5,11,10,9,8,7,6,15,14,13,12,11,10,9,8,7,11,10,9,8,12,11,10,9,12,11,10,12,11,14,13,12,15,14,13,14]),(1,[2,1,0,3,2,1,10,9,8,7,6,5,4,3,2,11,10,9,8,7,6,5,4,3,15,14,13,12,11,10,9,8,7,12,11,10,9,8,12,11,12,14,13]),(4,[11,10,9,8,7,6,5,4,3,2,1,0,3,2,6,5,4,3,7,6,5,4,9,8,7,6,5,15,14,13,12,11,10,9,8,7,6,13,12,11,10,9,8,7,13,12,11,10,9,8,14,13,12,11,10,9,13,12,11,10,15,14,13,12,15,14,13,14,15]),(4,[10,9,8,7,6,5,4,3,2,1,0,4,3,2,5,4,3,13,12,11,10,9,8,7,6,5,4,9,8,7,6,5,11,10,9,8,7,6,14,13,12,11,10,9,8,7,13,12,11,10,9,8,12,11,10,9,13,12,11,10,11,14,13,12,15,14,13,14,15]),(5,[3,2,13,12,11,10,9,8,7,6,5,9,8,7,6,8,7,12,11,10,9,8,10,9,12,11,10,15,14,13,12,11,13,12,14,15])]
private def r8 : List Route := []
private def r9 : List Route := [(6,[3,5,7,6,14,13,12,11,10,9,8,7,10,9,8,10,9,15,14,13,12,11,10,15,14,13,12,11,13,12,13,15,14,15]),(6,[2,3,5,7,6,13,12,11,10,9,8,7,11,10,9,8,10,9,15,14,13,12,11,10,15,14,13,12,11,13,12,13,14,15])]
private def r10 : List Route := []
private def r11 : List Route := []
private def r12 : List Route := []
private def t0 : List Route := []
set_option maxRecDepth 12000 in
private def t1 : List Route := [(0,[]),(1,[]),(0,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(1,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(2,[]),(3,[]),(2,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(3,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(4,[]),(5,[]),(4,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(5,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(6,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(7,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(8,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(9,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(10,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(11,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(12,[])]
set_option maxRecDepth 12000 in
private def t2 : List Route := [(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(19,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(21,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(20,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(22,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(23,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(24,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(13,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(14,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(15,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(18,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(16,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(17,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(27,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(25,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(26,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(28,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(29,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(30,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(31,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(32,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(34,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(35,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(36,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(33,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(40,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(37,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(38,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(39,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(42,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(43,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(41,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(44,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(45,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(51,[]),(52,[]),(53,[]),(54,[]),(55,[]),(56,[]),(57,[]),(58,[]),(59,[]),(60,[]),(61,[]),(62,[]),(63,[]),(64,[]),(65,[]),(66,[]),(67,[]),(68,[]),(69,[]),(70,[]),(71,[]),(72,[]),(73,[]),(74,[]),(75,[]),(76,[]),(77,[]),(78,[]),(79,[]),(80,[]),(81,[]),(82,[]),(83,[]),(84,[]),(85,[]),(86,[]),(87,[]),(88,[]),(89,[]),(90,[]),(91,[]),(92,[]),(93,[]),(94,[]),(95,[]),(96,[]),(97,[]),(98,[]),(99,[]),(100,[]),(101,[]),(102,[]),(103,[]),(104,[]),(105,[]),(106,[]),(107,[]),(108,[]),(109,[]),(110,[]),(111,[]),(112,[]),(113,[]),(114,[]),(115,[]),(116,[]),(117,[]),(118,[]),(119,[]),(120,[]),(68,[]),(121,[]),(122,[]),(123,[]),(124,[]),(125,[]),(126,[]),(127,[]),(128,[]),(129,[]),(130,[]),(131,[]),(132,[]),(133,[]),(134,[]),(135,[]),(136,[]),(137,[]),(138,[]),(139,[]),(140,[]),(141,[]),(142,[]),(143,[]),(144,[]),(145,[]),(146,[]),(147,[]),(48,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(49,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(50,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(51,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(53,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(52,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(45,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(46,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(47,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(64,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(65,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(55,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(56,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(54,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(57,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(58,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(61,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(59,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(60,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(62,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(63,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(95,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(94,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(96,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(66,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(67,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(68,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(70,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(69,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(71,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(74,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(75,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(72,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(73,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(76,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(77,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(78,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(79,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(80,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(81,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(82,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(83,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(85,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(84,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(87,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(86,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(88,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(90,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(89,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(91,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(92,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(93,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(148,[]),(148,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(149,[]),(150,[]),(151,[]),(98,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(99,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(100,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(101,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(102,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(103,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(105,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(104,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(106,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(107,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(108,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(109,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(97,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(113,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(114,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(116,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(115,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(117,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(112,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(111,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(110,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(68,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(122,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(121,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(123,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(126,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(127,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(124,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(125,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(128,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(129,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(130,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(131,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(133,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(132,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(135,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(134,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(136,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(137,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(138,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(139,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(140,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(142,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(141,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(143,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(144,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(145,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(147,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(146,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(119,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(118,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(120,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(150,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(149,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(151,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(152,[]),(152,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(153,[]),(153,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(154,[]),(155,[]),(156,[]),(157,[]),(158,[]),(159,[]),(160,[]),(161,[]),(162,[]),(163,[]),(154,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(155,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(156,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(157,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(158,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(159,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(160,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(161,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(162,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(163,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(164,[]),(165,[]),(164,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(165,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(166,[]),(167,[]),(168,[]),(169,[]),(166,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(167,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(168,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(169,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17])]
set_option maxRecDepth 12000 in
private def t3 : List Route := [(170,[]),(171,[]),(172,[]),(173,[]),(174,[]),(175,[]),(176,[]),(177,[]),(178,[]),(179,[]),(180,[]),(181,[]),(182,[]),(183,[]),(184,[]),(185,[]),(171,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(170,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(174,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(172,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(173,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(177,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(175,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(176,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(179,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(178,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(182,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(180,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(181,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(184,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(185,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(183,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(186,[]),(187,[]),(188,[]),(189,[]),(186,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(187,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(188,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(189,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(190,[]),(191,[]),(192,[]),(193,[]),(194,[]),(195,[]),(196,[]),(196,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(197,[]),(198,[]),(199,[]),(200,[]),(201,[]),(202,[]),(203,[]),(204,[]),(205,[]),(206,[]),(205,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(207,[]),(191,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(192,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(190,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(195,[]),(196,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(193,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(194,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(196,[]),(200,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(197,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(198,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(199,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(204,[]),(205,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(203,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(206,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(205,[]),(201,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(202,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(207,[]),(208,[]),(209,[]),(210,[]),(211,[]),(212,[]),(213,[]),(214,[]),(215,[]),(216,[]),(217,[]),(218,[]),(219,[]),(220,[]),(221,[]),(215,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(222,[]),(223,[]),(193,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(224,[]),(225,[]),(226,[]),(227,[]),(228,[]),(229,[]),(230,[]),(231,[]),(232,[]),(233,[]),(234,[]),(235,[]),(236,[]),(237,[]),(238,[]),(239,[]),(240,[]),(241,[]),(242,[]),(243,[]),(244,[]),(245,[]),(246,[]),(247,[]),(248,[]),(249,[]),(250,[]),(251,[]),(252,[]),(253,[]),(254,[]),(255,[]),(256,[]),(257,[]),(258,[]),(259,[]),(260,[]),(261,[]),(262,[]),(263,[]),(264,[]),(265,[]),(266,[]),(267,[]),(268,[]),(269,[]),(270,[]),(271,[]),(272,[]),(273,[]),(274,[]),(275,[]),(276,[]),(277,[]),(278,[]),(279,[]),(280,[]),(281,[]),(186,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(194,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(282,[]),(283,[]),(244,[]),(284,[]),(285,[]),(245,[]),(286,[]),(287,[]),(288,[]),(282,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(217,[]),(218,[]),(221,[]),(246,[]),(283,[]),(289,[]),(290,[]),(291,[]),(247,[]),(292,[]),(293,[]),(294,[]),(295,[]),(201,[]),(295,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(219,[]),(248,[]),(266,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(296,[]),(297,[]),(223,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(188,[]),(206,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(220,[]),(227,[]),(236,[]),(249,[]),(260,[]),(269,[]),(298,[]),(299,[]),(300,[]),(228,[]),(237,[]),(250,[]),(261,[]),(270,[]),(301,[]),(302,[]),(303,[]),(304,[]),(229,[]),(238,[]),(251,[]),(262,[]),(271,[]),(279,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(305,[]),(306,[]),(307,[]),(209,[]),(213,[]),(216,[]),(222,[]),(224,[]),(230,[]),(239,[]),(252,[]),(263,[]),(272,[]),(278,[]),(308,[]),(309,[]),(310,[]),(311,[]),(312,[]),(202,[]),(203,[]),(313,[]),(231,[]),(240,[]),(253,[]),(264,[]),(273,[]),(314,[]),(315,[]),(316,[]),(317,[]),(209,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(210,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(211,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(212,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(213,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(208,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(223,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(222,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(216,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(214,[]),(215,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(193,[]),(217,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(218,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(219,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(220,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(215,[]),(221,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(279,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(278,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(280,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(281,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(186,[]),(194,[]),(282,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(283,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(224,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(225,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(226,[]),(237,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(236,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(239,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(238,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(240,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(241,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(242,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(243,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(228,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(227,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(230,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(229,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(231,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(232,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(233,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(234,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(235,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(266,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(261,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(260,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(263,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(262,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(264,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(265,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(267,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(268,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(245,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(244,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(246,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(247,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(250,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(249,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(252,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(251,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(253,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(248,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(254,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(255,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(256,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(257,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(258,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(259,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(274,[]),(270,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(269,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(272,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(271,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(273,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(275,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(276,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(277,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(308,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(308,[]),(289,[]),(296,[]),(309,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(318,[]),(309,[]),(289,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(296,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(318,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(298,[]),(301,[]),(305,[]),(310,[]),(314,[]),(319,[]),(320,[]),(321,[]),(301,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(298,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(310,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(305,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(314,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(319,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(320,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(321,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(254,[]),(322,[]),(290,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(292,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(323,[]),(232,[]),(241,[]),(255,[]),(265,[]),(275,[]),(319,[]),(324,[]),(325,[]),(326,[]),(302,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(299,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(311,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(306,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(316,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(325,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(327,[]),(328,[]),(329,[]),(245,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(286,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(288,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(287,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(244,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(284,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(285,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(217,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(218,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(221,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(283,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(246,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(289,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(290,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(291,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(247,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(292,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(293,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(294,[]),(295,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(219,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(282,[]),(201,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(295,[]),(237,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(228,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(261,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(250,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(270,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(301,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(302,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(303,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(304,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(236,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(227,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(260,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(249,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(269,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(298,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(299,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(300,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(209,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(213,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(222,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(216,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(278,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(224,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(239,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(230,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(263,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(252,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(272,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(308,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(309,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(310,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(311,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(312,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(279,[]),(238,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(229,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(262,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(251,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(271,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(305,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(306,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(307,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(203,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(202,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(313,[]),(315,[]),(240,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(231,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(264,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(253,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(273,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(314,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(316,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(317,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(266,[]),(248,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(296,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(297,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(188,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(206,[]),(220,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(223,[]),(254,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(322,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(290,[]),(292,[]),(323,[]),(241,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(232,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(265,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(255,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(275,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(319,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(324,[]),(325,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(326,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(299,[]),(302,[]),(306,[]),(311,[]),(316,[]),(325,[]),(327,[]),(328,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(329,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(256,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(330,[]),(256,[]),(330,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(280,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(257,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(257,[]),(280,[]),(242,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(233,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(267,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(258,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(276,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(318,[]),(320,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(328,[]),(331,[]),(233,[]),(242,[]),(258,[]),(267,[]),(276,[]),(318,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(320,[]),(328,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(331,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(171,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(179,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(189,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(191,[]),(200,[]),(286,[]),(208,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(178,[]),(170,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(187,[]),(190,[]),(197,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(210,[]),(285,[]),(170,[]),(178,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(187,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(197,[]),(190,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(210,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(285,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(171,[]),(179,[]),(189,[]),(191,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(200,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(208,[]),(286,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(182,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(211,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(225,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(180,[]),(172,[]),(192,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(174,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(181,[]),(198,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(173,[]),(180,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(172,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(192,[]),(182,[]),(211,[]),(225,[]),(181,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(198,[]),(173,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(174,[]),(184,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(212,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(177,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(284,[]),(287,[]),(291,[]),(293,[]),(297,[]),(303,[]),(322,[]),(330,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(175,[]),(300,[]),(304,[]),(307,[]),(312,[]),(317,[]),(326,[]),(331,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(332,[]),(185,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(199,[]),(234,[]),(281,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(183,[]),(176,[]),(288,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(235,[]),(243,[]),(259,[]),(268,[]),(277,[]),(321,[]),(329,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(332,[]),(175,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(184,[]),(212,[]),(177,[]),(287,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(284,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(291,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(293,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(303,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(297,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(322,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(330,[]),(304,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(300,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(312,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(307,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(317,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(326,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(331,[]),(332,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(183,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(176,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(288,[]),(185,[]),(199,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(281,[]),(234,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(243,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(235,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(268,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(259,[5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(277,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(321,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17]),(329,[]),(332,[1,5,4,6,5,9,8,10,9,13,12,14,13,17,16,18,17])]
private def t4 : List Route := []
private def t5 : List Route := [(333,[]),(333,[1,3,5,8,10,12,14,16,18]),(334,[]),(334,[3,5,8,10,12,14,16,18]),(335,[]),(335,[1,3,5,8,10,12,14,16,18]),(336,[]),(336,[3,5,8,10,12,14,16,18]),(337,[]),(337,[3,5,8,10,12,14,16,18]),(338,[]),(338,[3,5,8,10,12,14,16,18]),(339,[]),(340,[]),(340,[3,5,8,10,12,14,16,18]),(341,[]),(342,[]),(343,[]),(341,[3,5,8,10,12,14,16,18]),(342,[3,5,8,10,12,14,16,18]),(343,[3,5,8,10,12,14,16,18]),(344,[]),(345,[]),(344,[3,5,8,10,12,14,16,18]),(345,[3,5,8,10,12,14,16,18])]
set_option maxRecDepth 12000 in
private def t6 : List Route := [(346,[]),(347,[]),(346,[1,3,5,8,10,12,14,16,18]),(347,[3,5,8,10,12,14,16,18]),(348,[]),(349,[]),(350,[]),(351,[]),(352,[]),(353,[]),(354,[]),(355,[]),(356,[]),(357,[]),(358,[]),(349,[3,5,8,10,12,14,16,18]),(348,[1,3,5,8,10,12,14,16,18]),(356,[3,5,8,10,12,14,16,18]),(352,[3,5,8,10,12,14,16,18]),(353,[3,5,8,10,12,14,16,18]),(354,[3,5,8,10,12,14,16,18]),(355,[3,5,8,10,12,14,16,18]),(357,[3,5,8,10,12,14,16,18]),(358,[3,5,8,10,12,14,16,18]),(350,[3,5,8,10,12,14,16,18]),(351,[3,5,8,10,12,14,16,18]),(359,[]),(360,[]),(361,[]),(362,[]),(363,[]),(364,[]),(359,[3,5,8,10,12,14,16,18]),(360,[3,5,8,10,12,14,16,18]),(361,[1,3,5,8,10,12,14,16,18]),(362,[3,5,8,10,12,14,16,18]),(363,[1,3,5,8,10,12,14,16,18]),(364,[1,3,5,8,10,12,14,16,18]),(365,[]),(366,[]),(367,[]),(368,[]),(369,[]),(370,[]),(371,[]),(372,[]),(373,[]),(365,[1,3,5,8,10,12,14,16,18]),(366,[1,3,5,8,10,12,14,16,18]),(367,[1,3,5,8,10,12,14,16,18]),(368,[3,5,8,10,12,14,16,18]),(369,[3,5,8,10,12,14,16,18]),(371,[3,5,8,10,12,14,16,18]),(370,[3,5,8,10,12,14,16,18]),(372,[3,5,8,10,12,14,16,18]),(373,[3,5,8,10,12,14,16,18]),(374,[]),(375,[]),(376,[]),(377,[]),(378,[]),(379,[]),(374,[3,5,8,10,12,14,16,18]),(375,[3,5,8,10,12,14,16,18]),(376,[3,5,8,10,12,14,16,18]),(378,[3,5,8,10,12,14,16,18]),(379,[3,5,8,10,12,14,16,18]),(377,[3,5,8,10,12,14,16,18]),(380,[]),(381,[]),(382,[]),(383,[]),(384,[]),(385,[]),(380,[3,5,8,10,12,14,16,18]),(381,[3,5,8,10,12,14,16,18]),(383,[3,5,8,10,12,14,16,18]),(384,[3,5,8,10,12,14,16,18]),(382,[3,5,8,10,12,14,16,18]),(385,[3,5,8,10,12,14,16,18]),(386,[]),(387,[]),(386,[3,5,8,10,12,14,16,18]),(387,[3,5,8,10,12,14,16,18]),(388,[]),(389,[]),(388,[1,3,5,8,10,12,14,16,18]),(389,[3,5,8,10,12,14,16,18]),(390,[]),(391,[]),(392,[]),(393,[]),(394,[]),(395,[]),(396,[]),(397,[]),(398,[]),(399,[]),(390,[3,5,8,10,12,14,16,18]),(391,[3,5,8,10,12,14,16,18]),(392,[3,5,8,10,12,14,16,18]),(393,[3,5,8,10,12,14,16,18]),(394,[3,5,8,10,12,14,16,18]),(395,[3,5,8,10,12,14,16,18]),(396,[3,5,8,10,12,14,16,18]),(397,[3,5,8,10,12,14,16,18]),(399,[3,5,8,10,12,14,16,18]),(398,[3,5,8,10,12,14,16,18]),(400,[]),(400,[3,5,8,10,12,14,16,18]),(401,[]),(402,[]),(403,[]),(404,[]),(405,[]),(406,[]),(407,[]),(408,[]),(409,[]),(410,[]),(411,[]),(412,[]),(413,[]),(414,[]),(415,[]),(416,[]),(417,[]),(418,[]),(419,[]),(420,[]),(421,[]),(422,[]),(423,[]),(424,[]),(425,[]),(426,[]),(427,[]),(428,[]),(429,[]),(430,[]),(431,[]),(432,[]),(433,[]),(434,[]),(435,[]),(436,[]),(437,[]),(438,[]),(439,[]),(440,[]),(441,[]),(442,[]),(443,[]),(444,[]),(445,[]),(446,[]),(447,[]),(448,[]),(449,[]),(450,[]),(451,[]),(452,[]),(453,[]),(454,[]),(401,[1,3,5,8,10,12,14,16,18]),(402,[1,3,5,8,10,12,14,16,18]),(403,[1,3,5,8,10,12,14,16,18]),(404,[3,5,8,10,12,14,16,18]),(405,[3,5,8,10,12,14,16,18]),(406,[]),(407,[3,5,8,10,12,14,16,18]),(408,[3,5,8,10,12,14,16,18]),(409,[3,5,8,10,12,14,16,18]),(410,[1,3,5,8,10,12,14,16,18]),(411,[3,5,8,10,12,14,16,18]),(412,[1,3,5,8,10,12,14,16,18]),(413,[1,3,5,8,10,12,14,16,18]),(414,[1,3,5,8,10,12,14,16,18]),(415,[1,3,5,8,10,12,14,16,18]),(416,[1,3,5,8,10,12,14,16,18]),(417,[1,3,5,8,10,12,14,16,18]),(418,[3,5,8,10,12,14,16,18]),(419,[3,5,8,10,12,14,16,18]),(420,[1,3,5,8,10,12,14,16,18]),(421,[1,3,5,8,10,12,14,16,18]),(426,[1,3,5,8,10,12,14,16,18]),(427,[3,5,8,10,12,14,16,18]),(428,[3,5,8,10,12,14,16,18]),(429,[1,3,5,8,10,12,14,16,18]),(430,[1,3,5,8,10,12,14,16,18]),(422,[1,3,5,8,10,12,14,16,18]),(423,[3,5,8,10,12,14,16,18]),(424,[1,3,5,8,10,12,14,16,18]),(425,[1,3,5,8,10,12,14,16,18]),(431,[1,3,5,8,10,12,14,16,18]),(434,[3,5,8,10,12,14,16,18]),(435,[3,5,8,10,12,14,16,18]),(432,[3,5,8,10,12,14,16,18]),(433,[3,5,8,10,12,14,16,18]),(439,[3,5,8,10,12,14,16,18]),(440,[3,5,8,10,12,14,16,18]),(441,[3,5,8,10,12,14,16,18]),(446,[3,5,8,10,12,14,16,18]),(442,[3,5,8,10,12,14,16,18]),(443,[3,5,8,10,12,14,16,18]),(444,[3,5,8,10,12,14,16,18]),(445,[3,5,8,10,12,14,16,18]),(447,[3,5,8,10,12,14,16,18]),(436,[3,5,8,10,12,14,16,18]),(437,[3,5,8,10,12,14,16,18]),(438,[3,5,8,10,12,14,16,18]),(450,[3,5,8,10,12,14,16,18]),(451,[3,5,8,10,12,14,16,18]),(452,[3,5,8,10,12,14,16,18]),(448,[3,5,8,10,12,14,16,18]),(449,[3,5,8,10,12,14,16,18]),(453,[3,5,8,10,12,14,16,18]),(454,[3,5,8,10,12,14,16,18]),(455,[]),(456,[]),(457,[]),(458,[]),(459,[]),(460,[]),(461,[]),(462,[]),(463,[]),(464,[]),(465,[]),(466,[]),(467,[]),(468,[]),(469,[]),(470,[]),(471,[]),(472,[]),(473,[]),(474,[]),(475,[]),(476,[]),(477,[]),(478,[]),(479,[]),(480,[]),(481,[]),(482,[]),(483,[]),(484,[]),(485,[]),(486,[]),(487,[]),(488,[]),(489,[]),(490,[]),(491,[]),(492,[]),(455,[1,3,5,8,10,12,14,16,18]),(456,[1,3,5,8,10,12,14,16,18]),(457,[1,3,5,8,10,12,14,16,18]),(458,[1,3,5,8,10,12,14,16,18]),(459,[1,3,5,8,10,12,14,16,18]),(461,[3,5,8,10,12,14,16,18]),(462,[3,5,8,10,12,14,16,18]),(463,[3,5,8,10,12,14,16,18]),(468,[3,5,8,10,12,14,16,18]),(464,[3,5,8,10,12,14,16,18]),(465,[3,5,8,10,12,14,16,18]),(466,[3,5,8,10,12,14,16,18]),(467,[3,5,8,10,12,14,16,18]),(469,[3,5,8,10,12,14,16,18]),(460,[3,5,8,10,12,14,16,18]),(471,[3,5,8,10,12,14,16,18]),(470,[3,5,8,10,12,14,16,18]),(472,[3,5,8,10,12,14,16,18]),(473,[3,5,8,10,12,14,16,18]),(474,[3,5,8,10,12,14,16,18]),(481,[3,5,8,10,12,14,16,18]),(482,[3,5,8,10,12,14,16,18]),(483,[3,5,8,10,12,14,16,18]),(485,[3,5,8,10,12,14,16,18]),(484,[3,5,8,10,12,14,16,18]),(486,[3,5,8,10,12,14,16,18]),(475,[3,5,8,10,12,14,16,18]),(476,[3,5,8,10,12,14,16,18]),(477,[3,5,8,10,12,14,16,18]),(478,[3,5,8,10,12,14,16,18]),(479,[3,5,8,10,12,14,16,18]),(480,[3,5,8,10,12,14,16,18]),(491,[3,5,8,10,12,14,16,18]),(492,[3,5,8,10,12,14,16,18]),(487,[3,5,8,10,12,14,16,18]),(488,[3,5,8,10,12,14,16,18]),(489,[3,5,8,10,12,14,16,18]),(490,[3,5,8,10,12,14,16,18]),(493,[]),(493,[3,5,8,10,12,14,16,18])]
set_option maxRecDepth 12000 in
private def t7 : List Route := [(494,[]),(494,[3,5,8,10,12,14,16,18]),(495,[]),(496,[]),(497,[]),(498,[]),(499,[]),(500,[]),(501,[]),(500,[3,5,8,10,12,14,16,18]),(499,[3,5,8,10,12,14,16,18]),(497,[3,5,8,10,12,14,16,18]),(498,[3,5,8,10,12,14,16,18]),(495,[1,3,5,8,10,12,14,16,18]),(496,[3,5,8,10,12,14,16,18]),(501,[3,5,8,10,12,14,16,18]),(502,[]),(503,[]),(504,[]),(505,[]),(506,[]),(503,[3,5,8,10,12,14,16,18]),(502,[3,5,8,10,12,14,16,18]),(504,[3,5,8,10,12,14,16,18]),(505,[3,5,8,10,12,14,16,18]),(506,[3,5,8,10,12,14,16,18]),(507,[]),(508,[]),(509,[]),(510,[]),(511,[]),(512,[]),(513,[]),(514,[]),(508,[1,3,5,8,10,12,14,16,18]),(507,[1,3,5,8,10,12,14,16,18]),(510,[1,3,5,8,10,12,14,16,18]),(509,[1,3,5,8,10,12,14,16,18]),(511,[1,3,5,8,10,12,14,16,18]),(512,[1,3,5,8,10,12,14,16,18]),(513,[1,3,5,8,10,12,14,16,18]),(514,[1,3,5,8,10,12,14,16,18]),(515,[]),(516,[]),(515,[3,5,8,10,12,14,16,18]),(516,[3,5,8,10,12,14,16,18]),(517,[]),(518,[]),(519,[]),(504,[]),(520,[]),(495,[]),(496,[]),(517,[]),(518,[3,5,8,10,12,14,16,18]),(519,[]),(495,[1,3,5,8,10,12,14,16,18]),(496,[3,5,8,10,12,14,16,18]),(504,[3,5,8,10,12,14,16,18]),(520,[3,5,8,10,12,14,16,18]),(521,[]),(522,[]),(523,[]),(524,[]),(524,[3,5,8,10,12,14,16,18]),(521,[3,5,8,10,12,14,16,18]),(522,[3,5,8,10,12,14,16,18]),(523,[3,5,8,10,12,14,16,18]),(525,[]),(526,[]),(527,[]),(528,[]),(527,[3,5,8,10,12,14,16,18]),(525,[3,5,8,10,12,14,16,18]),(526,[3,5,8,10,12,14,16,18]),(528,[3,5,8,10,12,14,16,18]),(529,[]),(530,[]),(531,[]),(532,[]),(533,[]),(534,[]),(535,[]),(536,[]),(537,[]),(538,[]),(539,[]),(540,[]),(541,[]),(542,[]),(543,[]),(544,[]),(545,[]),(546,[]),(547,[]),(533,[3,5,8,10,12,14,16,18]),(534,[3,5,8,10,12,14,16,18]),(535,[3,5,8,10,12,14,16,18]),(536,[3,5,8,10,12,14,16,18]),(537,[3,5,8,10,12,14,16,18]),(539,[3,5,8,10,12,14,16,18]),(538,[3,5,8,10,12,14,16,18]),(540,[3,5,8,10,12,14,16,18]),(530,[3,5,8,10,12,14,16,18]),(531,[3,5,8,10,12,14,16,18]),(529,[3,5,8,10,12,14,16,18]),(532,[3,5,8,10,12,14,16,18]),(541,[1,3,5,8,10,12,14,16,18]),(542,[3,5,8,10,12,14,16,18]),(543,[3,5,8,10,12,14,16,18]),(544,[1,3,5,8,10,12,14,16,18]),(545,[3,5,8,10,12,14,16,18]),(546,[1,3,5,8,10,12,14,16,18]),(547,[3,5,8,10,12,14,16,18]),(548,[]),(549,[]),(550,[]),(551,[]),(552,[]),(553,[]),(554,[]),(555,[]),(556,[]),(557,[]),(558,[]),(559,[]),(560,[]),(561,[]),(562,[]),(563,[]),(564,[]),(565,[]),(566,[]),(548,[1,3,5,8,10,12,14,16,18]),(549,[3,5,8,10,12,14,16,18]),(550,[3,5,8,10,12,14,16,18]),(551,[3,5,8,10,12,14,16,18]),(552,[3,5,8,10,12,14,16,18]),(554,[3,5,8,10,12,14,16,18]),(553,[3,5,8,10,12,14,16,18]),(555,[3,5,8,10,12,14,16,18]),(558,[3,5,8,10,12,14,16,18]),(559,[3,5,8,10,12,14,16,18]),(561,[3,5,8,10,12,14,16,18]),(560,[3,5,8,10,12,14,16,18]),(562,[3,5,8,10,12,14,16,18]),(563,[3,5,8,10,12,14,16,18]),(564,[3,5,8,10,12,14,16,18]),(565,[3,5,8,10,12,14,16,18]),(566,[3,5,8,10,12,14,16,18]),(556,[3,5,8,10,12,14,16,18]),(557,[3,5,8,10,12,14,16,18]),(567,[]),(568,[]),(569,[]),(570,[]),(571,[]),(572,[]),(573,[]),(574,[]),(575,[]),(576,[]),(577,[]),(578,[]),(571,[3,5,8,10,12,14,16,18]),(579,[]),(580,[]),(581,[]),(582,[]),(583,[]),(584,[]),(585,[]),(586,[]),(587,[]),(588,[]),(589,[]),(590,[]),(591,[]),(592,[]),(593,[]),(594,[]),(572,[3,5,8,10,12,14,16,18]),(580,[3,5,8,10,12,14,16,18]),(595,[]),(596,[]),(597,[]),(598,[]),(599,[]),(600,[]),(601,[]),(602,[]),(603,[]),(573,[3,5,8,10,12,14,16,18]),(581,[3,5,8,10,12,14,16,18]),(596,[1,3,5,8,10,12,14,16,18]),(604,[]),(605,[]),(606,[]),(607,[]),(608,[]),(609,[]),(583,[3,5,8,10,12,14,16,18]),(610,[]),(611,[]),(612,[]),(613,[]),(614,[]),(615,[]),(616,[]),(617,[]),(582,[3,5,8,10,12,14,16,18]),(618,[]),(584,[3,5,8,10,12,14,16,18]),(619,[]),(620,[]),(544,[]),(574,[3,5,8,10,12,14,16,18]),(586,[3,5,8,10,12,14,16,18]),(597,[1,3,5,8,10,12,14,16,18]),(605,[1,3,5,8,10,12,14,16,18]),(621,[]),(622,[]),(623,[]),(624,[]),(505,[]),(587,[3,5,8,10,12,14,16,18]),(497,[]),(499,[]),(501,[]),(528,[]),(588,[3,5,8,10,12,14,16,18]),(625,[]),(626,[]),(568,[1,3,5,8,10,12,14,16,18]),(502,[3,5,8,10,12,14,16,18]),(518,[]),(569,[3,5,8,10,12,14,16,18]),(494,[3,5,8,10,12,14,16,18]),(500,[]),(521,[3,5,8,10,12,14,16,18]),(585,[3,5,8,10,12,14,16,18]),(627,[]),(522,[3,5,8,10,12,14,16,18]),(628,[]),(629,[]),(575,[3,5,8,10,12,14,16,18]),(589,[3,5,8,10,12,14,16,18]),(598,[1,3,5,8,10,12,14,16,18]),(606,[1,3,5,8,10,12,14,16,18]),(622,[1,3,5,8,10,12,14,16,18]),(630,[]),(631,[]),(632,[]),(633,[]),(634,[]),(635,[]),(636,[]),(590,[3,5,8,10,12,14,16,18]),(637,[]),(567,[]),(568,[1,3,5,8,10,12,14,16,18]),(569,[3,5,8,10,12,14,16,18]),(570,[]),(571,[3,5,8,10,12,14,16,18]),(572,[3,5,8,10,12,14,16,18]),(573,[3,5,8,10,12,14,16,18]),(574,[3,5,8,10,12,14,16,18]),(575,[3,5,8,10,12,14,16,18]),(577,[1,3,5,8,10,12,14,16,18]),(578,[3,5,8,10,12,14,16,18]),(576,[3,5,8,10,12,14,16,18]),(571,[]),(579,[]),(580,[3,5,8,10,12,14,16,18]),(581,[3,5,8,10,12,14,16,18]),(583,[3,5,8,10,12,14,16,18]),(582,[3,5,8,10,12,14,16,18]),(584,[3,5,8,10,12,14,16,18]),(586,[3,5,8,10,12,14,16,18]),(587,[3,5,8,10,12,14,16,18]),(588,[3,5,8,10,12,14,16,18]),(585,[3,5,8,10,12,14,16,18]),(589,[3,5,8,10,12,14,16,18]),(590,[3,5,8,10,12,14,16,18]),(593,[3,5,8,10,12,14,16,18]),(591,[3,5,8,10,12,14,16,18]),(592,[3,5,8,10,12,14,16,18]),(594,[1,3,5,8,10,12,14,16,18]),(572,[]),(580,[]),(595,[]),(596,[1,3,5,8,10,12,14,16,18]),(597,[1,3,5,8,10,12,14,16,18]),(598,[1,3,5,8,10,12,14,16,18]),(600,[1,3,5,8,10,12,14,16,18]),(599,[1,3,5,8,10,12,14,16,18]),(573,[]),(581,[]),(596,[]),(604,[]),(605,[1,3,5,8,10,12,14,16,18]),(606,[1,3,5,8,10,12,14,16,18]),(609,[1,3,5,8,10,12,14,16,18]),(607,[3,5,8,10,12,14,16,18]),(608,[1,3,5,8,10,12,14,16,18]),(582,[]),(618,[3,5,8,10,12,14,16,18]),(583,[]),(610,[3,5,8,10,12,14,16,18]),(611,[3,5,8,10,12,14,16,18]),(613,[3,5,8,10,12,14,16,18]),(612,[3,5,8,10,12,14,16,18]),(614,[3,5,8,10,12,14,16,18]),(615,[3,5,8,10,12,14,16,18]),(616,[3,5,8,10,12,14,16,18]),(617,[3,5,8,10,12,14,16,18]),(601,[1,3,5,8,10,12,14,16,18]),(602,[1,3,5,8,10,12,14,16,18]),(603,[3,5,8,10,12,14,16,18]),(584,[]),(620,[3,5,8,10,12,14,16,18]),(619,[3,5,8,10,12,14,16,18]),(568,[]),(502,[]),(518,[3,5,8,10,12,14,16,18]),(569,[]),(585,[]),(627,[3,5,8,10,12,14,16,18]),(494,[]),(500,[3,5,8,10,12,14,16,18]),(521,[]),(544,[1,3,5,8,10,12,14,16,18]),(574,[]),(586,[]),(597,[]),(605,[]),(621,[]),(622,[1,3,5,8,10,12,14,16,18]),(624,[1,3,5,8,10,12,14,16,18]),(623,[1,3,5,8,10,12,14,16,18]),(505,[3,5,8,10,12,14,16,18]),(587,[]),(499,[3,5,8,10,12,14,16,18]),(497,[3,5,8,10,12,14,16,18]),(501,[3,5,8,10,12,14,16,18]),(528,[3,5,8,10,12,14,16,18]),(588,[]),(626,[3,5,8,10,12,14,16,18]),(625,[3,5,8,10,12,14,16,18]),(522,[]),(628,[3,5,8,10,12,14,16,18]),(629,[3,5,8,10,12,14,16,18]),(575,[]),(589,[]),(598,[]),(606,[]),(622,[]),(630,[]),(632,[1,3,5,8,10,12,14,16,18]),(631,[1,3,5,8,10,12,14,16,18]),(635,[3,5,8,10,12,14,16,18]),(636,[3,5,8,10,12,14,16,18]),(633,[3,5,8,10,12,14,16,18]),(634,[3,5,8,10,12,14,16,18]),(590,[]),(637,[3,5,8,10,12,14,16,18]),(508,[1,3,5,8,10,12,14,16,18]),(601,[1,3,5,8,10,12,14,16,18]),(507,[1,3,5,8,10,12,14,16,18]),(515,[]),(520,[3,5,8,10,12,14,16,18]),(558,[3,5,8,10,12,14,16,18]),(610,[]),(603,[3,5,8,10,12,14,16,18]),(638,[]),(559,[3,5,8,10,12,14,16,18]),(611,[]),(510,[1,3,5,8,10,12,14,16,18]),(639,[]),(561,[3,5,8,10,12,14,16,18]),(607,[]),(612,[]),(618,[]),(619,[]),(625,[]),(627,[]),(637,[]),(640,[]),(509,[1,3,5,8,10,12,14,16,18]),(620,[3,5,8,10,12,14,16,18]),(626,[3,5,8,10,12,14,16,18]),(516,[]),(560,[3,5,8,10,12,14,16,18]),(613,[]),(511,[1,3,5,8,10,12,14,16,18]),(562,[3,5,8,10,12,14,16,18]),(614,[]),(512,[1,3,5,8,10,12,14,16,18]),(639,[1,3,5,8,10,12,14,16,18]),(641,[]),(638,[3,5,8,10,12,14,16,18]),(529,[]),(533,[]),(541,[]),(545,[]),(556,[]),(563,[3,5,8,10,12,14,16,18]),(615,[]),(633,[]),(635,[3,5,8,10,12,14,16,18]),(534,[]),(546,[]),(503,[]),(506,[]),(535,[]),(536,[]),(513,[1,3,5,8,10,12,14,16,18]),(548,[1,3,5,8,10,12,14,16,18]),(602,[1,3,5,8,10,12,14,16,18]),(549,[3,5,8,10,12,14,16,18]),(550,[3,5,8,10,12,14,16,18]),(498,[3,5,8,10,12,14,16,18]),(525,[3,5,8,10,12,14,16,18]),(551,[3,5,8,10,12,14,16,18]),(524,[]),(523,[3,5,8,10,12,14,16,18]),(527,[]),(526,[3,5,8,10,12,14,16,18]),(537,[]),(530,[3,5,8,10,12,14,16,18]),(552,[3,5,8,10,12,14,16,18]),(628,[3,5,8,10,12,14,16,18]),(514,[1,3,5,8,10,12,14,16,18]),(577,[1,3,5,8,10,12,14,16,18]),(594,[1,3,5,8,10,12,14,16,18]),(642,[]),(578,[3,5,8,10,12,14,16,18]),(593,[3,5,8,10,12,14,16,18]),(600,[1,3,5,8,10,12,14,16,18]),(609,[1,3,5,8,10,12,14,16,18]),(624,[1,3,5,8,10,12,14,16,18]),(632,[1,3,5,8,10,12,14,16,18]),(643,[]),(644,[]),(538,[]),(531,[3,5,8,10,12,14,16,18]),(554,[3,5,8,10,12,14,16,18]),(629,[3,5,8,10,12,14,16,18]),(564,[3,5,8,10,12,14,16,18]),(616,[]),(576,[]),(591,[]),(599,[]),(608,[]),(623,[]),(631,[]),(643,[]),(645,[]),(592,[]),(640,[3,5,8,10,12,14,16,18]),(539,[]),(542,[]),(553,[3,5,8,10,12,14,16,18]),(507,[]),(515,[3,5,8,10,12,14,16,18]),(520,[]),(558,[]),(603,[]),(610,[3,5,8,10,12,14,16,18]),(638,[3,5,8,10,12,14,16,18]),(508,[]),(601,[]),(559,[]),(611,[3,5,8,10,12,14,16,18]),(509,[]),(516,[3,5,8,10,12,14,16,18]),(560,[]),(613,[3,5,8,10,12,14,16,18]),(620,[]),(626,[]),(510,[]),(639,[1,3,5,8,10,12,14,16,18]),(561,[]),(607,[3,5,8,10,12,14,16,18]),(618,[3,5,8,10,12,14,16,18]),(612,[3,5,8,10,12,14,16,18]),(619,[3,5,8,10,12,14,16,18]),(627,[3,5,8,10,12,14,16,18]),(625,[3,5,8,10,12,14,16,18]),(637,[3,5,8,10,12,14,16,18]),(640,[3,5,8,10,12,14,16,18]),(511,[]),(562,[]),(614,[3,5,8,10,12,14,16,18]),(512,[]),(639,[]),(641,[]),(638,[]),(513,[]),(548,[]),(602,[]),(549,[]),(550,[]),(498,[]),(525,[]),(551,[]),(533,[3,5,8,10,12,14,16,18]),(529,[3,5,8,10,12,14,16,18]),(541,[1,3,5,8,10,12,14,16,18]),(545,[3,5,8,10,12,14,16,18]),(563,[]),(556,[3,5,8,10,12,14,16,18]),(635,[]),(615,[3,5,8,10,12,14,16,18]),(633,[3,5,8,10,12,14,16,18]),(534,[3,5,8,10,12,14,16,18]),(546,[1,3,5,8,10,12,14,16,18]),(503,[3,5,8,10,12,14,16,18]),(506,[3,5,8,10,12,14,16,18]),(535,[3,5,8,10,12,14,16,18]),(536,[3,5,8,10,12,14,16,18]),(523,[]),(524,[3,5,8,10,12,14,16,18]),(526,[]),(527,[3,5,8,10,12,14,16,18]),(530,[]),(537,[3,5,8,10,12,14,16,18]),(552,[]),(628,[]),(564,[]),(616,[3,5,8,10,12,14,16,18]),(576,[3,5,8,10,12,14,16,18]),(591,[3,5,8,10,12,14,16,18]),(599,[1,3,5,8,10,12,14,16,18]),(608,[1,3,5,8,10,12,14,16,18]),(623,[1,3,5,8,10,12,14,16,18]),(631,[1,3,5,8,10,12,14,16,18]),(645,[]),(643,[1,3,5,8,10,12,14,16,18]),(592,[3,5,8,10,12,14,16,18]),(640,[]),(553,[]),(539,[3,5,8,10,12,14,16,18]),(542,[3,5,8,10,12,14,16,18]),(514,[]),(577,[]),(594,[]),(642,[]),(578,[]),(593,[]),(600,[]),(609,[]),(624,[]),(632,[]),(644,[]),(643,[1,3,5,8,10,12,14,16,18]),(531,[]),(554,[]),(629,[]),(538,[3,5,8,10,12,14,16,18]),(565,[]),(617,[3,5,8,10,12,14,16,18]),(565,[3,5,8,10,12,14,16,18]),(617,[]),(532,[]),(540,[]),(543,[]),(547,[]),(555,[]),(557,[]),(566,[3,5,8,10,12,14,16,18]),(634,[]),(636,[3,5,8,10,12,14,16,18]),(540,[3,5,8,10,12,14,16,18]),(532,[3,5,8,10,12,14,16,18]),(543,[3,5,8,10,12,14,16,18]),(547,[3,5,8,10,12,14,16,18]),(566,[]),(555,[3,5,8,10,12,14,16,18]),(557,[3,5,8,10,12,14,16,18]),(636,[]),(634,[3,5,8,10,12,14,16,18])]
private def t8 : List Route := []
set_option maxRecDepth 12000 in
private def t9 : List Route := [(340,[1,0,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,3,4,5,13,12,11,10,9,8,7,6,8,14,13,12,11,10,14,13,12,11,17,16,15,14,13,12,17,16,15,14,13,17,16,15,14,15,17]),(10,[0,15,14,13,12,11,10,9,8,7,6,5,4,3,2,3,5,4,15,14,13,12,11,10,9,8,7,6,5,14,13,12,11,10,9,8,15,14,13,12,11,10,9,11,10,12,11,14,13,12,14,13,17,16,18,17,18]),(8,[1,0,14,13,12,11,10,9,8,7,6,5,4,3,2,3,15,14,13,12,11,10,9,8,7,6,5,4,5,6,9,8,10,9,14,13,12,11,10,15,14,13,12,11,14,16]),(342,[1,0,12,11,10,9,8,7,6,5,4,3,2,3,4,5,18,17,16,15,14,13,12,11,10,9,8,7,8,14,13,12,11,10,14,13,12,11,17,16,15,14,13,12,17,16,15,14,13,17,16,15,14,15,17]),(646,[]),(647,[]),(648,[])]
private def t10 : List Route := [(649,[]),(650,[]),(651,[]),(652,[]),(653,[]),(654,[]),(655,[]),(656,[]),(657,[]),(658,[]),(659,[]),(660,[]),(661,[]),(662,[]),(663,[]),(664,[]),(665,[]),(666,[]),(667,[]),(668,[]),(669,[]),(670,[]),(671,[]),(672,[]),(673,[]),(674,[]),(675,[]),(676,[]),(677,[]),(678,[]),(679,[]),(680,[]),(681,[]),(682,[]),(664,[]),(683,[]),(684,[]),(685,[]),(686,[]),(687,[]),(688,[]),(689,[]),(690,[]),(655,[]),(691,[]),(692,[]),(693,[]),(694,[]),(695,[]),(696,[]),(697,[]),(698,[]),(699,[]),(700,[]),(701,[]),(702,[]),(703,[]),(704,[])]
private def t11 : List Route := []
private def t12 : List Route := []
set_option maxRecDepth 12000 in
private def t13 : List Route := [(11,[1,0,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,3,14,13,12,11,10,9,8,7,6,5,4,6,5,15,14,13,12,11,10,9,16,15,14,13,12,11,12,13,18,17]),(7,[1,0,15,14,13,12,11,10,9,8,7,6,5,4,3,2,3,4,15,14,13,12,11,10,9,8,7,6,5,6,16,15,14,13,12,11,10,9,8,16,15,14,13,12,11,10,13,12,14,18,17,16,17,18]),(7,[1,0,14,13,12,11,10,9,8,7,6,5,4,3,2,3,5,4,15,14,13,12,11,10,9,8,7,6,5,6,15,14,13,12,11,10,9,8,9,16,15,14,13,12,11,10,14,13,12,13,14,17,16,18]),(11,[1,0,13,12,11,10,9,8,7,6,5,4,3,2,3,16,15,14,13,12,11,10,9,8,7,6,5,4,5,8,16,15,14,13,12,11,10,9,16,15,14,13,12,11,14,13,16,17]),(705,[]),(705,[4,6,8,10,12,16,15,14,16,15,16,18]),(706,[])]
set_option maxRecDepth 12000 in
private def t14 : List Route := [(707,[]),(708,[]),(709,[]),(709,[4,6,8,10,12,16,15,14,16,15,16,18]),(710,[]),(711,[]),(712,[]),(713,[]),(714,[]),(715,[]),(716,[]),(717,[]),(718,[]),(707,[4,6,8,10,12,16,15,14,16,15,16,18]),(708,[4,6,8,10,12,16,15,14,16,15,16,18]),(710,[4,6,8,10,12,16,15,14,16,15,16,18]),(712,[1,4,6,8,10,12,16,15,14,16,15,16,18]),(711,[4,6,8,10,12,16,15,14,16,15,16,18]),(714,[4,6,8,10,12,16,15,14,16,15,16,18]),(713,[4,6,8,10,12,16,15,14,16,15,16,18]),(716,[4,6,8,10,12,16,15,14,16,15,16,18]),(715,[4,6,8,10,12,16,15,14,16,15,16,18]),(717,[4,6,8,10,12,16,15,14,16,15,16,18]),(718,[4,6,8,10,12,16,15,14,16,15,16,18]),(719,[]),(720,[]),(720,[4,6,8,10,12,16,15,14,16,15,16,18]),(719,[4,6,8,10,12,16,15,14,16,15,16,18]),(721,[]),(721,[4,6,8,10,12,16,15,14,16,15,16,18]),(722,[]),(723,[]),(724,[]),(710,[4,6,8,10,12,16,15,14,16,15,16,18]),(725,[]),(726,[]),(727,[]),(728,[]),(729,[]),(730,[]),(731,[]),(722,[4,6,8,10,12,16,15,14,16,15,16,18]),(723,[4,6,8,10,12,16,15,14,16,15,16,18]),(724,[4,6,8,10,12,16,15,14,16,15,16,18]),(710,[]),(726,[4,6,8,10,12,16,15,14,16,15,16,18]),(725,[4,6,8,10,12,16,15,14,16,15,16,18]),(728,[4,6,8,10,12,16,15,14,16,15,16,18]),(727,[4,6,8,10,12,16,15,14,16,15,16,18]),(729,[4,6,8,10,12,16,15,14,16,15,16,18]),(730,[4,6,8,10,12,16,15,14,16,15,16,18]),(731,[4,6,8,10,12,16,15,14,16,15,16,18]),(732,[]),(732,[4,6,8,10,12,16,15,14,16,15,16,18]),(733,[]),(733,[4,6,8,10,12,16,15,14,16,15,16,18])]
private def t15 : List Route := []
private def t16 : List Route := []
set_option maxRecDepth 12000 in
private def t17 : List Route := [(345,[1,0,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,5,4,3,11,10,9,8,7,6,5,14,13,12,11,10,9,8,18,17,16,15,14,13,12,11,10,9,12,11,10,17,16,15,14,13,12,11,18,17,16,15,14,13,12,14,17,16,15,17,16]),(345,[1,0,15,14,13,12,11,10,9,8,7,6,5,4,3,2,4,3,12,11,10,9,8,7,6,5,15,14,13,12,11,10,9,8,17,16,15,14,13,12,11,10,9,11,10,17,16,15,14,13,12,11,18,17,16,15,14,13,12,13,14,17,16,15,17,16]),(343,[0,11,10,9,8,7,6,5,4,3,2,15,14,13,12,11,10,9,8,7,6,5,4,3,5,4,5,17,16,15,14,13,12,11,10,9,8,16,15,14,13,12,11,10,9,17,16,15,14,13,12,11,10,12,11,12,18,17,16,15,14,13,17,16,15,14,15,17,18]),(343,[0,10,9,8,7,6,5,4,3,2,16,15,14,13,12,11,10,9,8,7,6,5,4,3,6,5,4,5,18,17,16,15,14,13,12,11,10,9,8,15,14,13,12,11,10,9,17,16,15,14,13,12,11,10,13,12,11,18,17,16,15,14,13,17,16,15,14,15,17,18]),(734,[]),(734,[4,6,8,11,14,16,18]),(735,[])]
set_option maxRecDepth 12000 in
private def t18 : List Route := [(736,[]),(736,[4,6,8,11,14,16,18]),(737,[]),(738,[]),(738,[4,6,8,11,14,16,18]),(737,[4,6,8,11,14,16,18]),(739,[]),(740,[]),(741,[]),(742,[]),(743,[]),(744,[]),(745,[]),(746,[]),(747,[]),(748,[]),(749,[]),(739,[4,6,8,11,14,16,18]),(740,[4,6,8,11,14,16,18]),(741,[4,6,8,11,14,16,18]),(743,[4,6,8,11,14,16,18]),(742,[4,6,8,11,14,16,18]),(744,[4,6,8,11,14,16,18]),(745,[4,6,8,11,14,16,18]),(746,[4,6,8,11,14,16,18]),(747,[4,6,8,11,14,16,18]),(749,[4,6,8,11,14,16,18]),(748,[4,6,8,11,14,16,18]),(750,[]),(751,[]),(751,[4,6,8,11,14,16,18]),(752,[]),(753,[]),(754,[]),(755,[]),(756,[]),(757,[]),(752,[4,6,8,11,14,16,18]),(753,[4,6,8,11,14,16,18]),(754,[4,6,8,11,14,16,18]),(755,[4,6,8,11,14,16,18]),(756,[4,6,8,11,14,16,18]),(757,[4,6,8,11,14,16,18]),(741,[]),(758,[]),(759,[]),(760,[]),(761,[]),(762,[]),(763,[]),(764,[]),(741,[4,6,8,11,14,16,18]),(758,[4,6,8,11,14,16,18]),(759,[4,6,8,11,14,16,18]),(760,[4,6,8,11,14,16,18]),(761,[4,6,8,11,14,16,18]),(762,[4,6,8,11,14,16,18]),(764,[4,6,8,11,14,16,18]),(763,[4,6,8,11,14,16,18])]
private def t19 : List Route := []
private def t20 : List Route := []
private def t21 : List Route := []
private def t22 : List Route := [(765,[]),(766,[]),(765,[5,4,6,5,9,8,11,10,9,12,11,14,18,17,16,18,17,18]),(766,[]),(765,[]),(765,[5,4,6,5,9,8,11,10,9,12,11,14,18,17,16,18,17,18])]
private def t23 : List Route := []
private def t24 : List Route := []
private def t25 : List Route := []
private def t26 : List Route := [(767,[]),(767,[8,10,12,14]),(767,[]),(767,[8,10,12,14])]
private def t27 : List Route := []
set_option maxHeartbeats 5000000 in
private theorem finish
  (lower0 : (levels normalized 5 16 4).all (fun b => false) = true)
  (lower1 : (levels normalized 5 15 4).all (fun b => false) = true)
  (lower2 : (levels normalized 5 14 4).all (fun b => false) = true)
  (lower3 : (levels normalized 5 13 4).all (fun b => b == root0) = true)
  (lower4 : (levels normalized 5 12 4).all (fun b => decide (b ∈ small)) = true)
  (grow0 : verify at17 7 (grow 6 3 root0) r0 = true)
  (grow1 : verify at17 7 (grow 6 4 root1) r1 = true)
  (grow2 : verify at17 7 (grow 6 4 root2) r2 = true)
  (grow3 : verify at17 7 (grow 6 4 root3) r3 = true)
  (grow4 : verify at17 7 (grow 6 4 root4) r4 = true)
  (grow5 : verify at17 7 (grow 6 4 root5) r5 = true)
  (grow6 : verify at17 7 (grow 6 4 root6) r6 = true)
  (grow7 : verify at17 7 (grow 6 4 root7) r7 = true)
  (grow8 : verify at17 7 (grow 6 4 root8) r8 = true)
  (grow9 : verify at17 7 (grow 6 4 root9) r9 = true)
  (grow10 : verify at17 7 (grow 6 4 root10) r10 = true)
  (grow11 : verify at17 7 (grow 6 4 root11) r11 = true)
  (grow12 : verify at17 7 (grow 6 4 root12) r12 = true)
  (join0 : verify at20 768 (pairsFor core0 0) t0 = true)
  (join1 : verify at20 768 (pairsFor core0 1) t1 = true)
  (join2 : verify at20 768 (pairsFor core0 2) t2 = true)
  (join3 : verify at20 768 (pairsFor core0 3) t3 = true)
  (join4 : verify at20 768 (pairsFor core1 0) t4 = true)
  (join5 : verify at20 768 (pairsFor core1 1) t5 = true)
  (join6 : verify at20 768 (pairsFor core1 2) t6 = true)
  (join7 : verify at20 768 (pairsFor core1 3) t7 = true)
  (join8 : verify at20 768 (pairsFor core2 0) t8 = true)
  (join9 : verify at20 768 (pairsFor core2 1) t9 = true)
  (join10 : verify at20 768 (pairsFor core2 2) t10 = true)
  (join11 : verify at20 768 (pairsFor core2 3) t11 = true)
  (join12 : verify at20 768 (pairsFor core3 0) t12 = true)
  (join13 : verify at20 768 (pairsFor core3 1) t13 = true)
  (join14 : verify at20 768 (pairsFor core3 2) t14 = true)
  (join15 : verify at20 768 (pairsFor core3 3) t15 = true)
  (join16 : verify at20 768 (pairsFor core4 0) t16 = true)
  (join17 : verify at20 768 (pairsFor core4 1) t17 = true)
  (join18 : verify at20 768 (pairsFor core4 2) t18 = true)
  (join19 : verify at20 768 (pairsFor core4 3) t19 = true)
  (join20 : verify at20 768 (pairsFor core5 0) t20 = true)
  (join21 : verify at20 768 (pairsFor core5 1) t21 = true)
  (join22 : verify at20 768 (pairsFor core5 2) t22 = true)
  (join23 : verify at20 768 (pairsFor core5 3) t23 = true)
  (join24 : verify at20 768 (pairsFor core6 0) t24 = true)
  (join25 : verify at20 768 (pairsFor core6 1) t25 = true)
  (join26 : verify at20 768 (pairsFor core6 2) t26 = true)
  (join27 : verify at20 768 (pairsFor core6 3) t27 = true)
  : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H1_R1.H2 := by
  classical
  have toCore (d : Nat) (hd : d ≤ 4) (b g : Code)
      (hb : b ∈ levels normalized 5 (16-d) 4) (hg : g ∈ grow 6 d b) : Covered at17 7 g := by
    rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact Bool.false_ne_true (List.all_eq_true.mp lower0 b hb) |>.elim
    · exact Bool.false_ne_true (List.all_eq_true.mp lower1 b hb) |>.elim
    · exact Bool.false_ne_true (List.all_eq_true.mp lower2 b hb) |>.elim
    · have eq : b=root0 := beq_iff_eq.mp (List.all_eq_true.mp lower3 b hb)
      subst b
      exact verified grow0 hg
    · have h : b ∈ small := of_decide_eq_true (List.all_eq_true.mp lower4 b hb)
      simp only [small,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact verified grow1 hg
      · exact verified grow2 hg
      · exact verified grow3 hg
      · exact verified grow4 hg
      · exact verified grow5 hg
      · exact verified grow6 hg
      · exact verified grow7 hg
      · exact verified grow8 hg
      · exact verified grow9 hg
      · exact verified grow10 hg
      · exact verified grow11 hg
      · exact verified grow12 hg
  have toBook (b : Code) (hb : b ∈ cores) (i : Nat) (hi : i ≤ 3) (g : Code)
      (hg : g ∈ pairsFor b i) : Covered at20 768 g := by
    simp only [cores,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
    · exact verified join0 hg
    · exact verified join1 hg
    · exact verified join2 hg
    · exact verified join3 hg
    · exact verified join4 hg
    · exact verified join5 hg
    · exact verified join6 hg
    · exact verified join7 hg
    · exact verified join8 hg
    · exact verified join9 hg
    · exact verified join10 hg
    · exact verified join11 hg
    · exact verified join12 hg
    · exact verified join13 hg
    · exact verified join14 hg
    · exact verified join15 hg
    · exact verified join16 hg
    · exact verified join17 hg
    · exact verified join18 hg
    · exact verified join19 hg
    · exact verified join20 hg
    · exact verified join21 hg
    · exact verified join22 hg
    · exact verified join23 hg
    · exact verified join24 hg
    · exact verified join25 hg
    · exact verified join26 hg
    · exact verified join27 hg
  refine ⟨fun i => decode (at20 i.val),?_⟩
  intro V _ D _ size tri no7 bound mindeg
  let U : Finset V := Finset.univ
  have order : U.card = 20 := by simp [U,size]
  have non := Finset.card_pos.mp (show 0 < U.card by omega)
  have smallU : Small D U 7 := by
    intro S _ hi
    by_contra! h
    exact (no7.mono h) S ⟨hi,rfl⟩
  have aux (B : Finset V) (sz : B.card = 17) (s : Small D B 6) :
      ∃ l : List V, l.Nodup ∧ l.toFinset = B ∧ encode D l ∈ cores := by
    have n := Finset.card_pos.mp (show 0 < B.card by omega)
    have cap : B.Nonempty → ∃ x∈B, (B.filter (D.Adj x)).card ≤ 4 := by
      intro _
      by_contra! bad
      have eq : degrees (encode D B.toList) = B.toList.map (fun _ => 5) := by
        rw [degrees_encode]
        apply List.map_congr_left
        intro x hx
        rw [sizeAt_finset D B.nodup_toList,Finset.toList_toFinset]
        have hi := s (B.filter (D.Adj x)) (Finset.filter_subset ..) (neighbors_small D tri B x)
        have lo := bad x (Finset.mem_toList.mp hx)
        omega
      have en := energy (encode D B.toList)
      rw [eq,List.map_const',List.sum_replicate,Finset.length_toList,sz] at en
      change 85 = 2 * _ at en
      omega
    have hn (l : List V) := relabel_real D (renumber (encode D l)) l
    obtain ⟨r,fr,base,d,nd,all,len,_,hd,ha,hb,hc,hm,hs,cls⟩ :=
      split_data D tri (fun m => levels normalized 5 m 4) (fun _ => True) 5 B n 4 s cap
        (by simp) (fun C _ sc upper => levels_complete D tri normalized hn 5 C 4 sc upper)
    have grown := grow_complete D B 6 d tri s r fr base nd all len ha hb hc hm hs
    rw [sz] at cls
    obtain ⟨i,hi,sw,he⟩ := toCore d (hd.trans (min_le_left ..)) _ _ cls grown
    obtain ⟨l,perm,eq⟩ := relabel_real D sw (r::fr++base)
    refine ⟨l,perm.nodup_iff.mpr nd,?_,?_⟩
    · rw [← all]; ext x; exact List.mem_toFinset.trans (perm.mem_iff.trans List.mem_toFinset.symm)
    · rw [eq,he,at17,List.getElem?_eq_getElem (show i < cores.length from hi)]
      exact List.getElem_mem ..
  have deg (x : V) : (U.filter (D.Adj x)).card = D.degree x := by
    rw [← D.card_neighborFinset_eq_degree,D.neighborFinset_eq_filter]
  have upper : U.Nonempty → ∃ x∈U, (U.filter (D.Adj x)).card ≤ 2 := by
    intro _
    have : Nonempty V := non.to_subtype |>.map Subtype.val
    obtain ⟨x,hx⟩ := D.exists_minimal_degree_vertex
    exact ⟨x,Finset.mem_univ _,by rw [deg,← hx,mindeg]⟩
  have tight (x) (_ : x∈U) (h : (U.filter (D.Adj x)).card ≤ 2) : (U.filter (D.Adj x)).card = 2 :=
    le_antisymm h (by rw [deg,← mindeg]; exact D.minDegree_le_degree x)
  obtain ⟨r,fr,b,d,nd,all,len,hd,_,ha,hb,hc,hm,hs,cls⟩ :=
    split_data D tri (fun _ => cores) (· = 2) 6 U non 2 smallU upper tight
      (fun B ⟨k,hk,sz⟩ s _ => aux B (by omega) s)
  change d = 2 at hd
  subst hd
  obtain ⟨hcs,hu,guard,eq⟩ := extension_core D U 7 2 tri smallU r fr b nd all len ha hb hc hm hs
  let vs := r::fr++b
  have edges : edges_ (encode D vs) ≤ 48 := by
    have dg : degrees (encode D vs) = vs.map (fun x => D.degree x) := by
      rw [degrees_encode]
      apply List.map_congr_left
      intro x _
      rw [sizeAt_finset D nd,all,deg]
    have en := energy (encode D vs)
    have w := List.sum_toFinset (fun x => D.degree x) nd
    rw [all] at w
    rw [dg,← w] at en
    have tot := D.sum_degrees_eq_twice_card_edges
    change ∑ i, D.degree i = 2 * edges_ (encode D vs) at en
    omega
  have cost : edges_ (attach (contactsOf D b fr) (encode D b)) ≤ 48 := eq ▸ edges
  have low := of_decide_eq_true (List.all_eq_true.mp
    (show cores.all (fun c => decide (40 ≤ edges_ c)) = true by decide +kernel) _ cls)
  have ok := (Bool.and_eq_true_iff.mp (guard (contactsOf D b fr) [] (by simp))).1
  obtain ⟨i,hi,mem⟩ := make_pair _ _ hcs hu hs ok low cost
  obtain ⟨j,hj,sw,hr⟩ := toBook _ cls _ hi _ mem
  obtain ⟨l,perm,code⟩ := relabel_real D sw vs
  have yes : l.toFinset = Finset.univ := by
    change l.toFinset = U
    rw [← all]; ext x; exact List.mem_toFinset.trans (perm.mem_iff.trans List.mem_toFinset.symm)
  have iso := represent D size l (perm.nodup_iff.mpr nd) yes
  change encode D vs = _ at eq
  rw [code,eq,hr] at iso
  exact ⟨⟨j,hj⟩,iso⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem lower0 : (levels normalized 5 16 4).all (fun b => false) = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem lower1 : (levels normalized 5 15 4).all (fun b => false) = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem lower2 : (levels normalized 5 14 4).all (fun b => false) = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem lower3 : (levels normalized 5 13 4).all (fun b => b == root0) = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem lower4 : (levels normalized 5 12 4).all (fun b => decide (b ∈ small)) = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem grow0 : verify at17 7 (grow 6 3 root0) r0 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem grow1 : verify at17 7 (grow 6 4 root1) r1 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem grow2 : verify at17 7 (grow 6 4 root2) r2 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem grow3 : verify at17 7 (grow 6 4 root3) r3 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem grow4 : verify at17 7 (grow 6 4 root4) r4 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem grow5 : verify at17 7 (grow 6 4 root5) r5 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem grow6 : verify at17 7 (grow 6 4 root6) r6 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem grow7 : verify at17 7 (grow 6 4 root7) r7 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem grow8 : verify at17 7 (grow 6 4 root8) r8 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem grow9 : verify at17 7 (grow 6 4 root9) r9 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem grow10 : verify at17 7 (grow 6 4 root10) r10 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem grow11 : verify at17 7 (grow 6 4 root11) r11 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem grow12 : verify at17 7 (grow 6 4 root12) r12 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem join0 : verify at20 768 (pairsFor core0 0) t0 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem join1 : verify at20 768 (pairsFor core0 1) t1 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem join2 : verify at20 768 (pairsFor core0 2) t2 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem join3 : verify at20 768 (pairsFor core0 3) t3 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem join4 : verify at20 768 (pairsFor core1 0) t4 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem join5 : verify at20 768 (pairsFor core1 1) t5 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem join6 : verify at20 768 (pairsFor core1 2) t6 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem join7 : verify at20 768 (pairsFor core1 3) t7 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem join8 : verify at20 768 (pairsFor core2 0) t8 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem join9 : verify at20 768 (pairsFor core2 1) t9 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem join10 : verify at20 768 (pairsFor core2 2) t10 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem join11 : verify at20 768 (pairsFor core2 3) t11 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem join12 : verify at20 768 (pairsFor core3 0) t12 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem join13 : verify at20 768 (pairsFor core3 1) t13 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem join14 : verify at20 768 (pairsFor core3 2) t14 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem join15 : verify at20 768 (pairsFor core3 3) t15 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem join16 : verify at20 768 (pairsFor core4 0) t16 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem join17 : verify at20 768 (pairsFor core4 1) t17 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem join18 : verify at20 768 (pairsFor core4 2) t18 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem join19 : verify at20 768 (pairsFor core4 3) t19 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem join20 : verify at20 768 (pairsFor core5 0) t20 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem join21 : verify at20 768 (pairsFor core5 1) t21 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem join22 : verify at20 768 (pairsFor core5 2) t22 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem join23 : verify at20 768 (pairsFor core5 3) t23 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem join24 : verify at20 768 (pairsFor core6 0) t24 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem join25 : verify at20 768 (pairsFor core6 1) t25 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem join26 : verify at20 768 (pairsFor core6 2) t26 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem join27 : verify at20 768 (pairsFor core6 3) t27 = true := by decide +kernel
end OMA.RamseyFinite

open OMA.RamseyFinite in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H1_R1.H2 :=
  finish lower0 lower1 lower2 lower3 lower4 grow0 grow1 grow2 grow3 grow4 grow5 grow6 grow7 grow8 grow9 grow10 grow11 grow12 join0 join1 join2 join3 join4 join5 join6 join7 join8 join9 join10 join11 join12 join13 join14 join15 join16 join17 join18 join19 join20 join21 join22 join23 join24 join25 join26 join27
