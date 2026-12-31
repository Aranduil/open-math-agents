import OMAReductions.R_sync_rank_conjecture_R2_H2_R1_H2_R2_H3_R1_H2_R1

-- Credit: @sashaMSU for the radius-sensitive adaptation below.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/406585
-- Credit: @iKzN for the original linear interpolation proof, adapted here.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58a8547197fadd5636e0b2c0452e998b1e1be58b/reductions/sync-rank-conjecture.R2.H2.R1.H2.R2.lean
-- Credit: @Cube-Oakley for the private helpers horizon, lift_bound,
-- run_append and same_class, via #406585.

/-
Keep the dimension bound e+l, where e = n-dr. The only extra letters
needed in the tests come from extending a word into a minimum class.
Use the supplied paths of length at most R for this extension, so the
total length tested is e+l+1+R even when l is much larger than R.
-/

open OMA.S_sync_rank_conjecture Finset Module
namespace LinearFibre
variable {n k : ℕ}

private lemma horizon (F : List (Fin k) → (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ))
    (nil : ∀ x, F [] x = x)
    (step : ∀ a w x, F (a :: w) x = F w (F [a] x))
    (V U T : Submodule ℚ (Fin n → ℚ)) (L : ℕ)
    (budget : finrank ℚ V ≤ finrank ℚ U + L)
    (safe : ∀ x ∈ U, ∀ w : List (Fin k), w.length ≤ L + 1 → F w x ∈ V)
    (holds : ∀ x ∈ U, ∀ w : List (Fin k), w.length ≤ L → F w x ∈ T)
    (breaks : ∃ x ∈ U, ∃ w, F w x ∉ T) : False := by
  let W : ℕ → Submodule ℚ (Fin n → ℚ) := fun i =>
    { carrier := {x | (∀ w : List (Fin k), w.length ≤ i → F w x ∈ V) ∧
                        ∀ w : List (Fin k), w.length < i → F w x ∈ T}
      zero_mem' := ⟨fun w _ => by rw [map_zero]; exact V.zero_mem,
        fun w _ => by rw [map_zero]; exact T.zero_mem⟩
      add_mem' := fun {x y} hx hy =>
        ⟨fun w h => by rw [map_add]; exact V.add_mem (hx.1 w h) (hy.1 w h),
          fun w h => by rw [map_add]; exact T.add_mem (hx.2 w h) (hy.2 w h)⟩
      smul_mem' := fun c x hx =>
        ⟨fun w h => by rw [map_smul]; exact V.smul_mem c (hx.1 w h),
          fun w h => by rw [map_smul]; exact T.smul_mem c (hx.2 w h)⟩ }
  have stay (i : ℕ) (hi : i ≤ L+1) : U ≤ W i :=
    fun x hx => ⟨fun w h => safe x hx w (by omega),fun w h => holds x hx w (by omega)⟩
  have decr (i : ℕ) (hi : i ≤ L) : W (i+1) < W i := by
    refine ⟨fun x hx => ⟨fun w h => hx.1 w (by omega),fun w h => hx.2 w (by omega)⟩, ?_⟩
    intro back
    have stable (a : Fin k) (x) (hx : x ∈ W i) : F [a] x ∈ W i := by
      have h := back hx
      constructor
      · intro w hw
        rw [← step]
        exact h.1 _ (by simp [hw])
      · intro w hw
        rw [← step]
        exact h.2 _ (by simp [hw])
    have all (w : List (Fin k)) (x) (hx : x ∈ W i) : F w x ∈ T := by
      induction w generalizing x with
      | nil => exact (back hx).2 [] (by simp)
      | cons a w ih => rw [step]; exact ih _ (stable a x hx)
    obtain ⟨x,hx,w,hw⟩ := breaks
    exact hw (all w x (stay i (by omega) hx))
  have lose (i : ℕ) (hi : i ≤ L+1) : finrank ℚ (W i) + i ≤ finrank ℚ V := by
    induction i with
    | zero =>
      apply Submodule.finrank_mono
      intro x hx
      simpa only [nil] using hx.1 [] (by simp)
    | succ j ih =>
      have a := ih (by omega)
      have b := Submodule.finrank_lt_finrank_of_lt (decr j (by omega))
      omega
  have a := lose (L+1) le_rfl
  have b := Submodule.finrank_mono (stay (L+1) le_rfl)
  omega

/-- If all vectors of V can be copied on B from U, at most one
dimension per remaining coordinate is lost. -/
private lemma lift_bound (V U : Submodule ℚ (Fin n → ℚ))
    (f : Fin n → Fin n) (B : Finset (Fin n))
    (lift : ∀ x ∈ V, ∃ y ∈ U, ∀ i ∈ B, x i = y (f i)) :
    finrank ℚ V ≤ finrank ℚ U + (n - B.card) := by
  let M : (U × (↥(Bᶜ) → ℚ)) →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun p i => if h : i ∈ B then p.1.val (f i) else p.2 ⟨i,mem_compl.mpr h⟩
      map_add' := by
        intro p q
        funext i
        simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,Pi.add_apply]
        split <;> rfl
      map_smul' := by
        intro r p
        funext i
        simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,
          Pi.smul_apply,RingHom.id_apply]
        split <;> rfl }
  have sub : V ≤ LinearMap.range M := by
    intro x hx
    obtain ⟨y,hy,eq⟩ := lift x hx
    refine ⟨(⟨y,hy⟩,fun i => x i.val), ?_⟩
    funext i
    by_cases h : i ∈ B
    · simpa [M,h] using (eq i h).symm
    · simp [M,h]
  have le := (Submodule.finrank_mono sub).trans (LinearMap.finrank_range_le M)
  rwa [Module.finrank_prod,Module.finrank_pi,Fintype.card_coe,card_compl,Fintype.card_fin] at le

private theorem run_append (δ : Aut n k) (u v : List (Fin k)) (x : Fin n) :
    act δ (u ++ v) x = act δ v (act δ u x) := List.foldl_append

/-- Every word induces a permutation of the classes. Prepending it
cannot increase the number of classes or identify two of them. -/
private theorem same_class (δ : Aut n k) (m : List (Fin k))
    (fixed : ∀ x y, (∃ v, act δ v x = act δ v y) → act δ m x = act δ m y)
    (w : List (Fin k)) (x y : Fin n) :
    act δ m (act δ w x) = act δ m (act δ w y) ↔ act δ m x = act δ m y := by
  classical
  let g := act δ m
  let f := act δ (w ++ m)
  let I := univ.image g
  let J := univ.image f
  have ref (a b) (h : f a = f b) : g a = g b := fixed a b ⟨w ++ m,h⟩
  have sub : J ⊆ I := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨act δ w b,mem_univ _,(run_append δ w m b).symm⟩
  have pick (z : Fin n) : ∃ a, z ∈ J → f a = z := by
    by_cases h : z ∈ J
    · obtain ⟨a,_,ha⟩ := mem_image.mp h
      exact ⟨a,fun _ => ha⟩
    · exact ⟨x,fun hz => (h hz).elim⟩
  choose s hs using pick
  have at_f (a) : g (s (f a)) = g a :=
    ref _ _ (hs _ (mem_image_of_mem _ (mem_univ _)))
  have surj : I ⊆ J.image (g ∘ s) := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨f b,mem_image_of_mem _ (mem_univ _),at_f b⟩
  have inj : Set.InjOn (g ∘ s) (J : Set (Fin n)) :=
    card_image_iff.mp (le_antisymm card_image_le ((card_le_card sub).trans (card_le_card surj)))
  rw [← run_append,← run_append]
  exact ⟨ref x y,fun h => inj (mem_image_of_mem _ (mem_univ x)) (mem_image_of_mem _ (mem_univ y))
    ((at_f x).trans (h.trans (at_f y).symm))⟩

private lemma section_values (C J : Finset (Fin n)) (f : Fin n → Fin n)
    (onto : C.image f = J) (pos : 0 < J.card) :
    ∃ B ⊆ C, B.card + 1 = J.card ∧
      ∀ x : Fin n → ℚ, ∃ z : Fin n → ℚ, (∑ j ∈ J, z j) = 0 ∧ ∀ i ∈ B, z (f i) = x i := by
  obtain ⟨a,ha⟩ := card_pos.mp pos
  have pick (i : Fin n) : ∃ p, i ∈ J → p ∈ C ∧ f p = i := by
    by_cases h : i ∈ J
    · obtain ⟨p,hp,e⟩ := mem_image.mp (show i ∈ C.image f by rwa [onto])
      exact ⟨p,fun _ => ⟨hp,e⟩⟩
    exact ⟨a,fun e => (h e).elim⟩
  choose p hp using pick
  have inj : Set.InjOn p ↑(J.erase a) := by
    intro i hi j hj h
    exact (hp i (mem_of_mem_erase hi)).2.symm.trans
      ((congrArg f h).trans (hp j (mem_of_mem_erase hj)).2)
  refine ⟨(J.erase a).image p,?_,?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (hp i (mem_of_mem_erase hi)).1
  · rw [card_image_iff.mpr inj,card_erase_of_mem ha]; omega
  intro x
  let z := fun i => if i = a then -(∑ j ∈ J.erase a, x (p j)) else x (p i)
  have hz (i) (hi : i ∈ J.erase a) : z i = x (p i) := if_neg (mem_erase.mp hi).1
  refine ⟨z,?_,?_⟩
  · rw [← sum_erase_add J z ha, sum_congr rfl hz]
    simp [z]
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  rw [(hp i (mem_of_mem_erase hi)).2,hz i hi]

/-- A word takes a fibre onto its entire share of the image. -/
private lemma fibre_image (δ : Aut n k) (g : Fin n → Fin n)
    (stable : ∀ w x y, g (act δ w x) = g (act δ w y) ↔ g x = g y)
    (w : List (Fin k)) (x : Fin n) :
    (univ.filter fun p => g p = g x).image (act δ w) =
    (univ.image (act δ w)).filter fun p => g p = g (act δ w x) := by
  ext p
  simp only [mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨⟨q,rfl⟩,(stable w q x).mpr hq⟩
  rintro ⟨⟨q,rfl⟩,hq⟩
  exact ⟨q,(stable w q x).mp hq,rfl⟩

private lemma tests (δ : Aut n k) (g : Fin n → Fin n) (d L l : ℕ)
    (stable : ∀ w x y, g (act δ w x) = g (act δ w y) ↔ g x = g y)
    (many : ∀ w : List (Fin k), w.length ≤ L+1+l → ∀ i ∈ univ.image g,
      d ≤ ((univ.image (act δ w)).filter fun x => g x = i).card) :
    let C := fun i => univ.filter fun x => g x = i
    ∀ x : Fin n, ∀ w : List (Fin k), w.length ≤ L+1+l →
      (C (g (act δ w x))).card = d →
      (C (g x)).image (act δ w) = C (g (act δ w x)) := by
  intro C x w hw h
  unfold C
  rw [fibre_image δ g stable]
  exact eq_of_subset_of_card_le (filter_subset_filter _ (subset_univ _))
    (h.le.trans (many w hw _ (mem_image_of_mem _ (mem_univ _))))

/-- Interpolate arbitrary data on d-1 representatives of each large
class. The last representative balances the pullback. Small classes
retain all coordinates because the input already sums to zero there. -/
private lemma coords (δ : Aut n k) (g : Fin n → Fin n) (d L R : ℕ) (hd : 2 ≤ d)
    (stable : ∀ w x y, g (act δ w x) = g (act δ w y) ↔ g x = g y)
    (many : ∀ w : List (Fin k), w.length ≤ L+1+R → ∀ i ∈ univ.image g,
      d ≤ ((univ.image (act δ w)).filter fun x => g x = i).card) :
    let I := univ.image g
    let C := fun i => univ.filter fun x => g x = i
    (∀ i ∈ I, d ≤ (C i).card) →
    (∀ i ∈ I, d < (C i).card → ∃ b, ∃ v : List (Fin k), g b = i ∧
        v.length ≤ R ∧ (C (g (act δ v b))).card = d) →
    ∀ i ∈ I, ∃ B ⊆ C i, B.card + (if d < (C i).card then 1 else 0) = d ∧
      ∀ x : Fin n → ℚ, ((C i).card = d → (∑ p ∈ C i, x p) = 0) →
      ∃ y : Fin n → ℚ, (∀ p ∈ B, y p = x p) ∧
        ∀ a : Fin n, (C (g a)).card = d → ∀ w : List (Fin k), w.length ≤ L+1 →
          g (act δ w a) = i → (∑ p ∈ C (g a), y (act δ w p)) = 0 := by
  intro I C low paths i hi
  have onto := tests δ g d L R stable many
  by_cases small : (C i).card = d
  · refine ⟨C i,Subset.rfl,by simp [small],?_⟩
    intro x hx
    refine ⟨x,fun _ _ => rfl,?_⟩
    intro a ha w hw he
    have eq : (C (g a)).image (act δ w) = C i := by
      rw [← he]
      exact onto a w (by omega) (by change (C _).card = d; rwa [he])
    have inj : Set.InjOn (act δ w) ↑(C (g a)) :=
      card_image_iff.mp (by rw [eq,ha,small])
    rw [← sum_image inj,eq]
    exact hx small
  have lower := low i hi
  obtain ⟨b,v,eb,len,sz⟩ := paths i hi (lt_of_le_of_ne lower (Ne.symm small))
  let J := C (g (act δ v b))
  change J.card = d at sz
  have hits : (C i).image (act δ v) = J := by
    rw [← eb]
    exact onto b v (by omega) sz
  obtain ⟨B,sub,num,extn⟩ := section_values _ _ _ hits (by rw [sz]; omega)
  refine ⟨B,sub,?_,?_⟩
  · rw [if_pos (lt_of_le_of_ne (low i hi) (Ne.symm small)),num,sz]
  intro x _
  obtain ⟨f,hf,matchB⟩ := extn x
  refine ⟨fun p => f (act δ v p),matchB,?_⟩
  intro a ha w hw he
  have tag : g (act δ (w ++ v) a) = g (act δ v b) := by
    rw [run_append]
    exact (stable v _ _).mpr (he.trans eb.symm)
  have eq : (C (g a)).image (act δ (w ++ v)) = J := by
    rw [onto a (w ++ v) (by rw [List.length_append]; omega)
      (by change (C _).card = d; rw [tag]; exact sz)]
    rw [tag]
  have inj : Set.InjOn (act δ (w ++ v)) ↑(C (g a)) :=
    card_image_iff.mp (by rw [eq,ha,sz])
  rw [← eq, sum_image inj] at hf
  simpa only [run_append] using hf

private lemma imbalance (g : Fin n → Fin n) (d : ℕ) (hd : 2 ≤ d) (i p : Fin n)
    (hi : (univ.filter fun x => g x = i).card = d) (hp : g p = i) :
    ∃ f : Fin n → ℚ, f p = 1 ∧ ∀ j, (∑ x ∈ univ with g x = j, f x) = 0 := by
  let C := univ.filter fun x => g x = i
  have pm : p ∈ C := mem_filter.mpr ⟨mem_univ _,hp⟩
  have siz : C.card = d := hi
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (C.erase p).card by rw [card_erase_of_mem pm]; omega)
  obtain ⟨ne,hq⟩ := mem_erase.mp hq
  have hq' := (mem_filter.mp hq).2
  refine ⟨fun x => (if x = p then 1 else 0) - (if x = q then 1 else 0),by simp [Ne.symm ne],?_⟩
  intro j
  simp [sum_sub_distrib,hp,hq']

private lemma linear_test (δ : Aut n k) (m : List (Fin k)) (d R : ℕ) (hd : 2 ≤ d)
    (hc : ∀ p q, ∃ w, act δ w p = q)
    (fixed : ∀ x y, (∃ w, act δ w x = act δ w y) → act δ m x = act δ m y) :
    let I := univ.image (act δ m)
    let C := fun i => univ.filter fun x => act δ m x = i
    (∀ i ∈ I, d ≤ (C i).card) → (∃ i ∈ I, (C i).card = d) →
    (∀ i ∈ I, d < (C i).card → ∃ b, ∃ v : List (Fin k), act δ m b = i ∧
        v.length ≤ R ∧ (C (act δ m (act δ v b))).card = d) →
    let l := (I.filter fun i => d < (C i).card).card
    ∃ w : List (Fin k), w.length ≤ 1 + (n - d * rank δ m) + l + R ∧
      ∃ i ∈ I, ((univ.image (act δ w)).filter fun x => act δ m x = i).card < d := by
  classical
  intro I C low someClass paths l
  let g := act δ m
  have stable := same_class δ m fixed
  let L := n - d * rank δ m + l
  by_contra! deny
  have many (w : List (Fin k)) (hw : w.length ≤ L+1+R) (i) (hi : i ∈ I) :
      d ≤ ((univ.image (act δ w)).filter fun x => g x = i).card :=
    deny w (by unfold L at hw; omega) i hi
  have parts := coords δ g d L R hd stable many low paths
  choose! B sub num extn using parts
  let A := I.biUnion B
  have bound : n - A.card ≤ L := by
    have dis : (I : Set (Fin n)).PairwiseDisjoint B := by
      intro i hi j hj ne
      apply disjoint_left.mpr
      intro p hp hq
      exact ne (((mem_filter.mp (sub i hi hp)).2).symm.trans (mem_filter.mp (sub j hj hq)).2)
    have count : (∑ i ∈ I, ((B i).card + if d < (C i).card then 1 else 0)) = I.card * d :=
      sum_const_nat num
    rw [sum_add_distrib,← card_biUnion dis,sum_boole] at count
    change A.card + l = rank δ m * d at count
    rw [mul_comm] at count
    unfold L
    omega
  let V : Submodule ℚ (Fin n → ℚ) :=
    { carrier := {x | ∀ i ∈ I, (C i).card = d → (∑ p ∈ C i, x p) = 0}
      zero_mem' := fun i _ _ => by simp
      add_mem' := fun {x y} hx hy i hi eq => by
        simp only [Pi.add_apply,sum_add_distrib,hx i hi eq,hy i hi eq,add_zero]
      smul_mem' := fun r x hx i hi eq => by
        simp only [Pi.smul_apply,← Finset.smul_sum,hx i hi eq,smul_zero] }
  let F : List (Fin k) → (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) := fun w =>
    { toFun := fun f p => f (act δ w.reverse p)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have nil (x) : F [] x = x := rfl
  have step (a) (w) (x) : F (a :: w) x = F w (F [a] x) := by
    ext p
    simp [F,run_append]
  let U : Submodule ℚ (Fin n → ℚ) :=
    { carrier := {x | ∀ w : List (Fin k), w.length ≤ L+1 → F w x ∈ V}
      zero_mem' := fun w _ => by rw [map_zero]; exact V.zero_mem
      add_mem' := fun {x y} hx hy w hw => by rw [map_add]; exact V.add_mem (hx w hw) (hy w hw)
      smul_mem' := fun r x hx w hw => by rw [map_smul]; exact V.smul_mem r (hx w hw) }
  have lift (x) (hx : x ∈ V) : ∃ y ∈ U, ∀ p ∈ A, x p = y p := by
    choose! Z agree ok using fun i hi => extn i hi x (hx i hi)
    refine ⟨fun p => Z (g p) p,?_,?_⟩
    · intro w hw i hi eq
      obtain ⟨a,_,ha⟩ := mem_image.mp hi
      let j := g (act δ w.reverse a)
      have hj : j ∈ I := mem_image_of_mem _ (mem_univ _)
      have z := ok j hj a (by rw [show g a = i from ha]; exact eq) w.reverse (by simpa using hw) rfl
      rw [← ha]
      refine Eq.trans (sum_congr rfl ?_) z
      intro p hp
      change Z (g (act δ w.reverse p)) _ = Z j _
      rw [show g (act δ w.reverse p) = j from (stable w.reverse p a).mpr (mem_filter.mp hp).2]
    intro p hp
    obtain ⟨i,hi,hb⟩ := mem_biUnion.mp hp
    change x p = Z (g p) p
    rw [show g p = i from (mem_filter.mp (sub i hi hb)).2]
    exact (agree i hi p hb).symm
  have budget := (lift_bound V U id A lift).trans (Nat.add_le_add_left bound _)
  apply horizon F nil step V U V L budget (fun _ hx w hw => hx w hw)
    (fun _ hx w hw => hx w (by omega))
  obtain ⟨i,hi,eq⟩ := someClass
  have sz := num i hi
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (B i).card by split at sz <;> omega)
  obtain ⟨x,one,zero⟩ := imbalance g d hd i p eq (mem_filter.mp (sub i hi hp)).2
  obtain ⟨y,hy,copy⟩ := lift x (fun j _ _ => zero j)
  obtain ⟨v,hv⟩ := hc i p
  refine ⟨y,hy,(m ++ v).reverse,?_⟩
  intro holds
  have bad := holds i hi eq
  have all (q) (hq : q ∈ C i) : F (m ++ v).reverse y q = 1 := by
    change y (act δ (m ++ v).reverse.reverse q) = 1
    rw [List.reverse_reverse,run_append,(mem_filter.mp hq).2,hv,
      ← copy p (mem_biUnion.mpr ⟨i,hi,hp⟩),one]
  rw [sum_congr rfl all,sum_const,eq,nsmul_eq_mul,mul_one] at bad
  exact (by exact_mod_cast (show d ≠ 0 by omega) : (d : ℚ) ≠ 0) bad

end LinearFibre

theorem OMA.solution : OMA.R_sync_rank_conjecture_R2_H2_R1_H2_R2_H3_R1_H2_R1.H1 := by
  intro n k δ m d R
  exact LinearFibre.linear_test δ m d R
