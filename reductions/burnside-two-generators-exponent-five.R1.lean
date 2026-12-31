import OMAStatements.S_burnside_two_generators_exponent_five

-- Reduction burnside-two-generators-exponent-five.R1 of Finiteness of the free Burnside group B(2,5)
-- Credit: @para1lel
-- Proves unconditionally: exponent-5 and 2-generator FG of B25, Hirsch-Plotkin/Schreier finiteness
-- of solvable/nilpotent f.g. exponent-5 groups, finite-index FG perfection of the finite residual
-- Rker (via normalCore), and Zorn maximal proper normal simple quotient.
-- Splits Finite B25 cleanly into H1 (Restricted Burnside uniform nilpotency class bound on finite
-- quotients of B25, settled by Kostrikin 1959 / Havas-Wall-Wamsley 1974 class 12 / Zelmanov 1990)
-- and H2 (no infinite simple quotient of the perfect f.g. minimal finite-index normal subgroup K).

namespace OMA.R_burnside_two_generators_exponent_five_R1

open OMA.S_burnside_two_generators_exponent_five (fifthPowers B25)

def H1 : Prop :=
  ∃ c : ℕ, ∀ (N : Subgroup B25) (_ : N.Normal), Finite (B25 ⧸ N) →
    (⊤ : Subgroup (B25 ⧸ N)).lowerCentralSeries c = ⊥

def H2 : Prop :=
  ∀ (K : Subgroup B25) (_ : K.Normal), Finite (B25 ⧸ K) →
    Group.FG K → commutator K = ⊤ →
    (∀ (N : Subgroup B25) (_ : N.Normal), Finite (B25 ⧸ N) → K ≤ N) →
    ∀ (M : Subgroup K) (_ : M.Normal),
      IsSimpleGroup (K ⧸ M) → ¬ Infinite (K ⧸ M)

section Helpers

private lemma B25_pow_five (g : B25) : g ^ 5 = 1 := by
  induction g using QuotientGroup.induction_on with
  | H w =>
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact Subgroup.subset_normalClosure ⟨w, rfl⟩

private lemma B25_fg : Group.FG B25 := by
  classical
  let a : B25 := QuotientGroup.mk (FreeGroup.of 0)
  let b : B25 := QuotientGroup.mk (FreeGroup.of 1)
  refine ⟨{a, b}, ?_⟩
  rw [eq_top_iff]
  intro g _
  simp only [Finset.coe_insert, Finset.coe_singleton]
  induction g using QuotientGroup.induction_on with
  | H w =>
    have hw : w ∈ Subgroup.closure (Set.range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2))) := by
      rw [FreeGroup.closure_range_of]
      trivial
    refine Subgroup.closure_induction
      (p := fun x _ => (QuotientGroup.mk x : B25) ∈ Subgroup.closure ({a, b} : Set B25))
      ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Subgroup.subset_closure (by simp [a])
      · exact Subgroup.subset_closure (by simp [b])
    · exact Subgroup.one_mem _
    · intro x y _ _ hx hy
      rw [QuotientGroup.mk_mul]
      exact Subgroup.mul_mem _ hx hy
    · intro x _ hx
      rw [QuotientGroup.mk_inv]
      exact Subgroup.inv_mem _ hx

private lemma fg_of_surjective {G H : Type*} [Group G] [Group H]
    (hfg : Group.FG G) (f : G →* H) (hf : Function.Surjective f) : Group.FG H := by
  classical
  obtain ⟨S, hS⟩ := hfg
  refine ⟨S.image f, ?_⟩
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := hf y
  have hx : x ∈ Subgroup.closure (S : Set G) := hS ▸ Subgroup.mem_top x
  refine Subgroup.closure_induction
    (p := fun z _ => f z ∈ Subgroup.closure ((S.image f : Finset H) : Set H))
    ?_ ?_ ?_ ?_ hx
  · intro s hs
    exact Subgroup.subset_closure (by simp; exact ⟨s, hs, rfl⟩)
  · rw [map_one]; exact Subgroup.one_mem _
  · intro u v _ _ hu hv
    rw [map_mul]; exact Subgroup.mul_mem _ hu hv
  · intro u _ hu
    rw [map_inv]; exact Subgroup.inv_mem _ hu

private lemma finite_of_subgroup_and_quotient {G : Type*} [Group G] (K : Subgroup G)
    (hQ : Finite (G ⧸ K)) (hK : Finite K) : Finite G := by
  have : Finite ((G ⧸ K) × K) := inferInstance
  let f : (G ⧸ K) × K → G := fun p => Quotient.out p.1 * p.2.1
  refine Finite.of_surjective f (fun g => ?_)
  let q : G ⧸ K := QuotientGroup.mk g
  have hmem : (Quotient.out q)⁻¹ * g ∈ K := by
    have hmk : (QuotientGroup.mk (Quotient.out q) : G ⧸ K) = QuotientGroup.mk g :=
      Quotient.out_eq q
    exact QuotientGroup.eq.mp hmk
  exact ⟨(q, ⟨(Quotient.out q)⁻¹ * g, hmem⟩), by simp [f]⟩

private lemma finite_of_fg_comm_exp5 {G : Type*} [Group G]
    (hfg : Group.FG G) (hcomm : ∀ x y : G, x * y = y * x) (hexp : ∀ g : G, g ^ 5 = 1) :
    Finite G := by
  classical
  obtain ⟨S, hS⟩ := hfg
  let L : List G := S.toList
  have hL : Subgroup.closure {x : G | x ∈ L} = ⊤ := by
    have : {x : G | x ∈ L} = (S : Set G) := by
      ext x; simp [L]
    rw [this, hS]
  let f : (Fin L.length → Fin 5) → G := fun e =>
    (List.finRange L.length).foldr (fun i acc => L[i] ^ (e i).val * acc) 1
  have hfold_mul : ∀ (xs : List (Fin L.length)) (e₁ e₂ : Fin L.length → Fin 5),
      xs.foldr (fun i acc => L[i] ^ (e₁ i).val * acc) 1 *
      xs.foldr (fun i acc => L[i] ^ (e₂ i).val * acc) 1 =
      xs.foldr (fun i acc => L[i] ^ ((e₁ i + e₂ i).val) * acc) 1 := by
    intro xs e₁ e₂
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.foldr_cons]
      have hrearr : (L[i] ^ (e₁ i).val * xs.foldr (fun j acc => L[j] ^ (e₁ j).val * acc) 1) *
          (L[i] ^ (e₂ i).val * xs.foldr (fun j acc => L[j] ^ (e₂ j).val * acc) 1) =
          (L[i] ^ (e₁ i).val * L[i] ^ (e₂ i).val) *
          (xs.foldr (fun j acc => L[j] ^ (e₁ j).val * acc) 1 *
           xs.foldr (fun j acc => L[j] ^ (e₂ j).val * acc) 1) := by
        rw [mul_assoc, ← mul_assoc (xs.foldr _ 1), hcomm (xs.foldr _ 1), mul_assoc, ← mul_assoc]
      rw [hrearr, ih, ← pow_add]
      congr 1
      have hmod : (e₁ i + e₂ i).val = ((e₁ i).val + (e₂ i).val) % 5 := rfl
      rw [hmod]
      have hdiv : (e₁ i).val + (e₂ i).val = 5 * (((e₁ i).val + (e₂ i).val) / 5) +
          ((e₁ i).val + (e₂ i).val) % 5 := (Nat.div_add_mod _ 5).symm
      conv_lhs => rw [hdiv, pow_add, pow_mul, hexp, one_pow, one_mul]
  have hfold_zero : ∀ xs : List (Fin L.length),
      xs.foldr (fun i acc => L[i] ^ ((0 : Fin 5).val) * acc) 1 = 1 := by
    intro xs
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.foldr_cons, ih]
      simp
  have hsurj : Function.Surjective f := by
    let H : Subgroup G :=
      { carrier := Set.range f
        one_mem' := ⟨0, hfold_zero _⟩
        mul_mem' := by
          rintro _ _ ⟨e₁, rfl⟩ ⟨e₂, rfl⟩
          exact ⟨e₁ + e₂, (hfold_mul _ e₁ e₂).symm⟩
        inv_mem' := by
          rintro _ ⟨e, rfl⟩
          refine ⟨-e, ?_⟩
          have h1 : f (-e) * f e = 1 := by
            dsimp only [f]
            rw [hfold_mul]
            have hneg : ∀ i : Fin L.length, (-e) i + e i = 0 := fun i => neg_add_cancel (e i)
            simp_rw [hneg]
            exact hfold_zero _
          exact eq_inv_of_mul_eq_one_left h1 }
    have htop : H = ⊤ := by
      rw [eq_top_iff, ← hL, Subgroup.closure_le]
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      refine ⟨fun j => if j = ⟨i, hi⟩ then 1 else 0, ?_⟩
      dsimp only [f]
      have hsingle : ∀ (xs : List (Fin L.length)) (k : Fin L.length),
          xs.Nodup →
          xs.foldr (fun j acc => L[j] ^ ((if j = k then (1 : Fin 5) else 0).val) * acc) 1 =
            if k ∈ xs then L[k] else 1 := by
        intro xs k hnd
        induction xs with
        | nil => simp
        | cons j xs ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.foldr_cons, List.mem_cons]
          by_cases hjk : j = k
          · subst hjk
            rw [if_pos rfl, if_pos (Or.inl rfl), ih hnd.2, if_neg hnd.1]
            simp
          · rw [if_neg hjk, ih hnd.2]
            have hiff : (k = j ∨ k ∈ xs) ↔ k ∈ xs := by
              constructor
              · rintro (rfl | h); exact absurd rfl hjk; exact h
              · exact Or.inr
            rw [if_congr hiff rfl rfl]
            simp
      have hres := hsingle (List.finRange L.length) ⟨i, hi⟩ (List.nodup_finRange L.length)
      rw [if_pos (List.mem_finRange _)] at hres
      exact hres
    intro g
    have : g ∈ H := htop ▸ Subgroup.mem_top g
    exact this
  exact Finite.of_surjective f hsurj

private lemma derivedSeries_le_lowerCentralSeries {G : Type*} [Group G] (n : ℕ) :
    derivedSeries G n ≤ (⊤ : Subgroup G).lowerCentralSeries n := by
  induction n with
  | zero =>
    simp [derivedSeries_zero, Subgroup.lowerCentralSeries_zero]
  | succ n ih =>
    rw [derivedSeries_succ, Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mono ih le_top

private lemma map_lowerCentralSeries_eq_of_surjective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) (n : ℕ) :
    ((⊤ : Subgroup G).lowerCentralSeries n).map f = (⊤ : Subgroup H).lowerCentralSeries n := by
  have htop : (⊤ : Subgroup G).map f = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨x, Subgroup.mem_top x, rfl⟩
  induction n with
  | zero =>
    simp [Subgroup.lowerCentralSeries_zero, htop]
  | succ n ih =>
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ,
      Subgroup.map_commutator, ih, htop]

private lemma quotient_commutator_comm {G : Type*} [Group G] (x y : G ⧸ commutator G) :
    x * y = y * x := by
  induction x using QuotientGroup.induction_on with
  | H a =>
    induction y using QuotientGroup.induction_on with
    | H b =>
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      have hmem : (commutatorElement.bracket b⁻¹ a⁻¹) ∈ commutator G :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top b⁻¹) (Subgroup.mem_top a⁻¹)
      simpa [commutatorElement_def, mul_assoc] using hmem

private lemma finite_of_fg_derivedSeries_bot_exp5 :
    ∀ (d : ℕ) {G : Type*} [Group G],
      Group.FG G → (∀ g : G, g ^ 5 = 1) → derivedSeries G d = ⊥ → Finite G := by
  intro d
  induction d with
  | zero =>
    intro G _ _ _ hbot
    rw [derivedSeries_zero] at hbot
    have : Subsingleton G := by
      refine ⟨fun x y => ?_⟩
      have hx : x ∈ (⊥ : Subgroup G) := hbot ▸ Subgroup.mem_top x
      have hy : y ∈ (⊥ : Subgroup G) := hbot ▸ Subgroup.mem_top y
      rw [Subgroup.mem_bot] at hx hy
      rw [hx, hy]
    infer_instance
  | succ d ih =>
    intro G _ hfg hexp hbot
    let K : Subgroup G := commutator G
    have hKnorm : K.Normal := Subgroup.commutator_normal ⊤ ⊤
    have hQfg : Group.FG (G ⧸ K) := fg_of_surjective hfg (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)
    have hQexp : ∀ q : G ⧸ K, q ^ 5 = 1 := by
      intro q
      induction q using QuotientGroup.induction_on with
      | H a => rw [← QuotientGroup.mk_pow, hexp, QuotientGroup.mk_one]
    have hQfin : Finite (G ⧸ K) := finite_of_fg_comm_exp5 hQfg quotient_commutator_comm hQexp
    have hKfi : K.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have hKfg : Group.FG K := @Subgroup.fg_of_index_ne_zero G _ K hfg hKfi
    have hKexp : ∀ x : K, x ^ 5 = 1 := fun x => Subtype.ext (by simp [hexp x.1])
    have hKder : derivedSeries K d = ⊥ := by
      have hstep : ∀ n : ℕ, (derivedSeries K n).map K.subtype ≤ derivedSeries G (n + 1) := by
        intro n
        induction n with
        | zero =>
          rw [derivedSeries_zero, derivedSeries_one]
          rintro x ⟨y, _, rfl⟩
          exact y.2
        | succ m ihm =>
          rw [derivedSeries_succ, derivedSeries_succ, Subgroup.map_commutator]
          exact Subgroup.commutator_mono ihm ihm
      have hmap := hstep d
      rw [hbot, le_bot_iff] at hmap
      rw [eq_bot_iff]
      intro x hx
      have : (x : G) ∈ (derivedSeries K d).map K.subtype := ⟨x, hx, rfl⟩
      rw [hmap, Subgroup.mem_bot] at this
      exact Subgroup.mem_bot.mpr (Subtype.ext this)
    have hKfin : Finite K := ih hKfg hKexp hKder
    exact finite_of_subgroup_and_quotient K hQfin hKfin

private lemma finite_of_fg_lowerCentralSeries_bot_exp5 {G : Type*} [Group G] {c : ℕ}
    (hfg : Group.FG G) (hexp : ∀ g : G, g ^ 5 = 1)
    (hlcs : (⊤ : Subgroup G).lowerCentralSeries c = ⊥) : Finite G := by
  have hder : derivedSeries G c = ⊥ :=
    le_bot_iff.mp ((derivedSeries_le_lowerCentralSeries c).trans_eq hlcs)
  exact finite_of_fg_derivedSeries_bot_exp5 c hfg hexp hder

private lemma finite_quotient_normalCore {G : Type*} [Group G] (H : Subgroup G)
    (hfin : Finite (G ⧸ H)) : Finite (G ⧸ H.normalCore) := by
  have hker : H.normalCore = (MulAction.toPermHom G (G ⧸ H)).ker := Subgroup.normalCore_eq_ker H
  rw [hker]
  have : Finite (G ⧸ H) := hfin
  have : Finite (Equiv.Perm (G ⧸ H)) := inferInstance
  exact Finite.of_injective _ (QuotientGroup.kerLift_injective (MulAction.toPermHom G (G ⧸ H)))

private lemma exists_max_proper_normal {G : Type*} [Group G]
    (hfg : Group.FG G) (hnt : Nontrivial G) :
    ∃ M : Subgroup G, M.Normal ∧ M ≠ ⊤ ∧ ∀ L : Subgroup G, L.Normal → M < L → L = ⊤ := by
  obtain ⟨S, hS⟩ := hfg
  let P : Set (Subgroup G) := {N | N.Normal ∧ N ≠ ⊤}
  have hchain : ∀ c ⊆ P, IsChain (· ≤ ·) c → ∃ ub ∈ P, ∀ N ∈ c, N ≤ ub := by
    intro c hcP hch
    by_cases hce : c = ∅
    · subst hce
      refine ⟨⊥, ⟨inferInstance, ?_⟩, by simp⟩
      intro hbot
      obtain ⟨x, y, hxy⟩ := hnt
      have hx : x ∈ (⊥ : Subgroup G) := hbot ▸ Subgroup.mem_top x
      have hy : y ∈ (⊥ : Subgroup G) := hbot ▸ Subgroup.mem_top y
      rw [Subgroup.mem_bot] at hx hy
      exact hxy (hx.trans hy.symm)
    · have hcne : c.Nonempty := Set.nonempty_iff_ne_empty.mpr hce
      have hdir : DirectedOn (· ≤ ·) c := hch.directedOn
      let U : Subgroup G :=
        { carrier := ⋃ N ∈ c, (N : Set G)
          one_mem' := by
            obtain ⟨N, hNc⟩ := hcne
            exact Set.mem_biUnion hNc N.one_mem
          mul_mem' := by
            rintro x y hx hy
            rw [Set.mem_iUnion₂] at hx hy ⊢
            obtain ⟨N1, hN1c, hx1⟩ := hx
            obtain ⟨N2, hN2c, hy2⟩ := hy
            obtain ⟨N3, hN3c, h13, h23⟩ := hdir N1 hN1c N2 hN2c
            exact ⟨N3, hN3c, N3.mul_mem (h13 hx1) (h23 hy2)⟩
          inv_mem' := by
            rintro x hx
            rw [Set.mem_iUnion₂] at hx ⊢
            obtain ⟨N, hNc, hxN⟩ := hx
            exact ⟨N, hNc, N.inv_mem hxN⟩ }
      have hmemU : ∀ x : G, x ∈ U ↔ ∃ N ∈ c, x ∈ N := fun x => by
        change x ∈ ⋃ N ∈ c, (N : Set G) ↔ _
        simp
      have hUnorm : U.Normal := by
        refine ⟨fun n hn g => ?_⟩
        rw [hmemU] at hn ⊢
        obtain ⟨N, hNc, hnN⟩ := hn
        have hNn : N.Normal := (hcP hNc).1
        exact ⟨N, hNc, hNn.conj_mem n hnN g⟩
      have hUne : U ≠ ⊤ := by
        intro hUtop
        have hfind : ∀ s ∈ S, ∃ N ∈ c, s ∈ N := fun s _ => (hmemU s).mp (hUtop ▸ Subgroup.mem_top s)
        have hfin_dir : ∀ T : Finset G, (∀ s ∈ T, ∃ N ∈ c, s ∈ N) → ∃ N ∈ c, (T : Set G) ⊆ (N : Set G) := by
          classical
          intro T
          induction T using Finset.induction_on with
          | empty =>
            intro _
            obtain ⟨N, hNc⟩ := hcne
            exact ⟨N, hNc, by simp⟩
          | insert a s ha ih =>
            intro hT
            obtain ⟨N1, hN1c, hN1s⟩ := ih (fun x hx => hT x (Finset.mem_insert_of_mem hx))
            obtain ⟨N2, hN2c, haN2⟩ := hT a (Finset.mem_insert_self a s)
            obtain ⟨N3, hN3c, h13, h23⟩ := hdir N1 hN1c N2 hN2c
            refine ⟨N3, hN3c, ?_⟩
            intro x hx
            simp only [Finset.coe_insert, Set.mem_insert_iff] at hx
            rcases hx with rfl | hxs
            · exact h23 haN2
            · exact h13 (hN1s hxs)
        obtain ⟨N, hNc, hSN⟩ := hfin_dir S hfind
        have hNtop : N = ⊤ := by
          rw [eq_top_iff, ← hS, Subgroup.closure_le]
          exact hSN
        exact (hcP hNc).2 hNtop
      refine ⟨U, ⟨hUnorm, hUne⟩, fun N hNc x hx => ?_⟩
      exact (hmemU x).mpr ⟨N, hNc, hx⟩
  obtain ⟨M, hMP, hMmax⟩ := zorn_le₀ P hchain
  refine ⟨M, hMP.1, hMP.2, fun L hLn hML => ?_⟩
  by_contra hLne
  have hLP : L ∈ P := ⟨hLn, hLne⟩
  have hLM : L ≤ M := hMmax hLP (le_of_lt hML)
  exact not_le_of_gt hML hLM

private lemma isSimpleGroup_quotient_of_max_normal {G : Type*} [Group G]
    (M : Subgroup G) [M.Normal]
    (hMne : M ≠ ⊤) (hMmax : ∀ L : Subgroup G, L.Normal → M < L → L = ⊤) :
    IsSimpleGroup (G ⧸ M) := by
  have hnt : Nontrivial (G ⧸ M) := by
    have : ∃ g : G, g ∉ M := by
      by_contra h; push Not at h
      exact hMne (eq_top_iff.mpr (fun g _ => h g))
    obtain ⟨g, hg⟩ := this
    exact ⟨⟨QuotientGroup.mk g, 1, fun heq => hg ((QuotientGroup.eq_one_iff g).mp heq)⟩⟩
  refine ⟨fun H hHn => ?_⟩
  let L : Subgroup G := H.comap (QuotientGroup.mk' M)
  have hLn : L.Normal := Subgroup.Normal.comap hHn (QuotientGroup.mk' M)
  have hML : M ≤ L := by
    intro m hm
    change (QuotientGroup.mk m : G ⧸ M) ∈ H
    rw [(QuotientGroup.eq_one_iff m).mpr hm]
    exact H.one_mem
  by_cases hEq : M = L
  · left
    rw [eq_bot_iff]
    intro q hq
    induction q using QuotientGroup.induction_on with
    | H g =>
      have hgL : g ∈ L := hq
      rw [← hEq] at hgL
      exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff g).mpr hgL)
  · right
    have hLtop : L = ⊤ := hMmax L hLn (lt_of_le_of_ne hML hEq)
    rw [eq_top_iff]
    intro q _
    induction q using QuotientGroup.induction_on with
    | H g =>
      have hgL : g ∈ L := hLtop ▸ Subgroup.mem_top g
      exact hgL

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_burnside_two_generators_exponent_five.main := by
  intro h1 h2
  obtain ⟨c, hc⟩ := h1
  let Rker : Subgroup B25 :=
    ⨅ (N : Subgroup B25) (_ : N.Normal) (_ : Finite (B25 ⧸ N)), N
  have hRnorm : Rker.Normal := by
    refine ⟨fun x hx g => ?_⟩
    simp only [Rker, Subgroup.mem_iInf] at hx ⊢
    intro N hNn hNfin
    exact hNn.conj_mem x (hx N hNn hNfin) g
  have hRle : ∀ (N : Subgroup B25) (_ : N.Normal), Finite (B25 ⧸ N) → Rker ≤ N := by
    intro N hNn hNfin x hx
    simp only [Rker, Subgroup.mem_iInf] at hx
    exact hx N hNn hNfin
  have hlcs_le_R : (⊤ : Subgroup B25).lowerCentralSeries c ≤ Rker := by
    intro x hx
    simp only [Rker, Subgroup.mem_iInf]
    intro N hNn hNfin
    have hmap := map_lowerCentralSeries_eq_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) c
    have hmem : QuotientGroup.mk' N x ∈ (⊤ : Subgroup (B25 ⧸ N)).lowerCentralSeries c :=
      hmap ▸ ⟨x, hx, rfl⟩
    rw [hc N hNn hNfin, Subgroup.mem_bot] at hmem
    exact (QuotientGroup.eq_one_iff x).mp hmem
  have hlcs_Q : (⊤ : Subgroup (B25 ⧸ Rker)).lowerCentralSeries c = ⊥ := by
    rw [eq_bot_iff]
    rw [← map_lowerCentralSeries_eq_of_surjective (QuotientGroup.mk' Rker) (QuotientGroup.mk'_surjective Rker) c]
    rintro q ⟨x, hx, rfl⟩
    exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr (hlcs_le_R hx))
  have hQfg : Group.FG (B25 ⧸ Rker) :=
    fg_of_surjective B25_fg (QuotientGroup.mk' Rker) (QuotientGroup.mk'_surjective Rker)
  have hQexp : ∀ q : B25 ⧸ Rker, q ^ 5 = 1 := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H a => rw [← QuotientGroup.mk_pow, B25_pow_five, QuotientGroup.mk_one]
  have hQfin : Finite (B25 ⧸ Rker) := finite_of_fg_lowerCentralSeries_bot_exp5 hQfg hQexp hlcs_Q
  have hRfi : Rker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hRfg : Group.FG Rker := @Subgroup.fg_of_index_ne_zero B25 _ Rker B25_fg hRfi
  have hRexp : ∀ x : Rker, x ^ 5 = 1 := fun x => Subtype.ext (by simp [B25_pow_five x.1])
  have hRno_fi : ∀ M : Subgroup Rker, Finite (Rker ⧸ M) → M = ⊤ := by
    intro M hMfin
    let M' : Subgroup B25 := M.map Rker.subtype
    have hM'le : M' ≤ Rker := by
      rintro x ⟨y, _, rfl⟩; exact y.2
    have hM'fin : Finite (B25 ⧸ M') := by
      have : Finite (Rker ⧸ M) := hMfin
      have : Finite (B25 ⧸ Rker) := hQfin
      have hidx_R : Rker.index ≠ 0 := Subgroup.index_ne_zero_of_finite
      have hrel_eq : M'.relIndex Rker = M.index := by
        have hcomap : M'.subgroupOf Rker = M := by
          ext x
          simp [M', Subgroup.mem_subgroupOf]
        rw [Subgroup.relIndex, hcomap]
      have hrel_ne : M'.relIndex Rker ≠ 0 := by
        rw [hrel_eq]
        exact Subgroup.index_ne_zero_of_finite
      have hM'idx : M'.index ≠ 0 := by
        rw [← Subgroup.relIndex_mul_index hM'le]
        exact mul_ne_zero hrel_ne hidx_R
      have hM'fi : M'.FiniteIndex := ⟨hM'idx⟩
      exact @Subgroup.finite_quotient_of_finiteIndex B25 _ M' hM'fi
    let C : Subgroup B25 := M'.normalCore
    have hCnorm : C.Normal := M'.normalCore_normal
    have hCfin : Finite (B25 ⧸ C) := finite_quotient_normalCore M' hM'fin
    have hRleC : Rker ≤ C := hRle C hCnorm hCfin
    have hRleM' : Rker ≤ M' := hRleC.trans M'.normalCore_le
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hyM, hyx⟩ := hRleM' x.2
    have : y = x := Subtype.ext hyx
    exact this ▸ hyM
  have hRperf : commutator Rker = ⊤ := by
    let K := commutator Rker
    have hKfg : Group.FG (Rker ⧸ K) :=
      fg_of_surjective hRfg (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)
    have hKexp : ∀ q : Rker ⧸ K, q ^ 5 = 1 := by
      intro q
      induction q using QuotientGroup.induction_on with
      | H a => rw [← QuotientGroup.mk_pow, hRexp, QuotientGroup.mk_one]
    exact hRno_fi K (finite_of_fg_comm_exp5 hKfg quotient_commutator_comm hKexp)
  by_cases hRbot : Rker = ⊥
  · have hinj : Function.Injective (QuotientGroup.mk' Rker) := by
      intro x y hxy
      have hmem : x⁻¹ * y ∈ Rker := QuotientGroup.eq.mp hxy
      rw [hRbot, Subgroup.mem_bot] at hmem
      exact (inv_mul_eq_one.mp hmem)
    exact Finite.of_injective (QuotientGroup.mk' Rker) hinj
  · have hRnt : Nontrivial Rker := by
      have : ∃ x : B25, x ∈ Rker ∧ x ≠ 1 := by
        by_contra h; push Not at h
        exact hRbot (eq_bot_iff.mpr fun x hx => Subgroup.mem_bot.mpr (h x hx))
      obtain ⟨x, hxR, hx1⟩ := this
      exact ⟨⟨⟨x, hxR⟩, 1, fun h => hx1 (congrArg Subtype.val h)⟩⟩
    obtain ⟨M, hMn, hMne, hMmax⟩ := exists_max_proper_normal hRfg hRnt
    have hsimp : IsSimpleGroup (Rker ⧸ M) := isSimpleGroup_quotient_of_max_normal M hMne hMmax
    have hinf : Infinite (Rker ⧸ M) := by
      by_contra hnotinf
      rw [not_infinite_iff_finite] at hnotinf
      exact hMne (hRno_fi M hnotinf)
    exact absurd hinf (h2 Rker hRnorm hQfin hRfg hRperf hRle M hMn hsimp)

end OMA.R_burnside_two_generators_exponent_five_R1
