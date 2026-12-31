import OMAStatements.S_mo_163011
import Mathlib

-- Credit: @pankajarm

namespace OMA.X163011
open OMA.S_mo_163011

instance abAdd (A : AbGroup) : Add A.Carrier := ⟨A.add⟩
instance abZero (A : AbGroup) : Zero A.Carrier := ⟨A.zero⟩
instance abNeg (A : AbGroup) : Neg A.Carrier := ⟨A.neg⟩

abbrev abACG (A : AbGroup) : AddCommGroup A.Carrier :=
  { AddGroup.ofLeftAxioms (G := A.Carrier) (fun a b c => A.add_assoc a b c)
      (fun a => A.zero_add a) (fun a => A.neg_add_cancel a) with
    add_comm := fun a b => A.add_comm a b }

instance abACGi (A : AbGroup) : AddCommGroup A.Carrier := abACG A

theorem add_def (A : AbGroup) (a b : A.Carrier) : A.add a b = a + b := rfl
theorem zero_def (A : AbGroup) : A.zero = (0 : A.Carrier) := rfl
theorem neg_def (A : AbGroup) (a : A.Carrier) : A.neg a = -a := rfl

theorem homZero {A B : AbGroup} (f : AbHom A B) : f.toFun 0 = 0 := by
  have h := f.map_add 0 0
  rw [add_def, add_def, add_zero] at h
  simpa using h

def toAH {A B : AbGroup} (f : AbHom A B) : A.Carrier →+ B.Carrier where
  toFun := f.toFun
  map_zero' := homZero f
  map_add' := f.map_add

theorem toAH_apply {A B : AbGroup} (f : AbHom A B) (x : A.Carrier) : toAH f x = f.toFun x := rfl

theorem nsmul_eq (A : AbGroup) : ∀ k (x : A.Carrier), nsmul A k x = k • x
  | 0, x => (zero_smul ℕ x).symm
  | k + 1, x => by rw [succ_nsmul, ← nsmul_eq A k x]; rfl

theorem finSum_eq (A : AbGroup) : ∀ n (f : Fin n → A.Carrier), finSum A n f = ∑ i : Fin n, f i
  | 0, f => by simp; rfl
  | n + 1, f => by
      rw [Fin.sum_univ_castSucc, ← finSum_eq A n]
      rfl

theorem mk_eq_iff (C : ChainComplex) (n : ℕ) (x y : Cycle C n) :
    mkHomology C n x = mkHomology C n y ↔ ∃ b, (C.d n).toFun b = x.1 + -y.1 :=
  Quotient.eq (r := homologySetoid C n)

theorem mk_congr (C : ChainComplex) (n : ℕ) (x y : Cycle C n) (h : x.1 = y.1) :
    mkHomology C n x = mkHomology C n y := congrArg _ (Subtype.ext h)

theorem nsmul_mk (C : ChainComplex) (n : ℕ) (x : Cycle C n) : ∀ k,
    ∃ c : Cycle C n, c.1 = k • x.1 ∧ homologyNsmul C n k (mkHomology C n x) = mkHomology C n c
  | 0 => ⟨cycleZero C n, by cases n <;> simp <;> rfl, rfl⟩
  | k + 1 => by
      obtain ⟨c, hc, h⟩ := nsmul_mk C n x k
      refine ⟨cycleAdd C n c x, ?_, ?_⟩
      · have : (cycleAdd C n c x).1 = c.1 + x.1 := by cases n <;> rfl
        rw [this, hc, succ_nsmul]
      · show homologyAdd C n (homologyNsmul C n k (mkHomology C n x)) (mkHomology C n x) = _
        rw [h]; rfl

theorem mk_surj {C : ChainComplex} {n : ℕ} (y : Homology C n) : ∃ x, mkHomology C n x = y :=
  Quotient.exists_rep y

def valAH {G : FiniteGroup} (C : GChainComplex G) (n : ℕ) :
    (fixedObj C n).Carrier →+ (C.obj n).Carrier where
  toFun := Subtype.val
  map_zero' := rfl
  map_add' := fun _ _ => rfl

theorem fixed_nsmul_val {G : FiniteGroup} (C : GChainComplex G) (n k : ℕ)
    (x : (fixedObj C n).Carrier) : (k • x).1 = k • x.1 := map_nsmul (valAH C n) k x

theorem norm_val {G : FiniteGroup} (C : GChainComplex G) (n : ℕ) (x : (C.obj n).Carrier) :
    (normChain C n x).1 = ∑ g : Fin G.order, (C.act g n).toFun x := finSum_eq _ _ _

theorem part1a {G : FiniteGroup} (C : GChainComplex G) (n : ℕ) (y : Homology (fixedComplex C) n) :
    transferHomology C n (inclHomology C n y) = homologyNsmul (fixedComplex C) n G.order y := by
  obtain ⟨x, rfl⟩ := mk_surj y
  obtain ⟨c, hc, h⟩ := nsmul_mk (fixedComplex C) n x G.order
  rw [h]
  apply mk_congr
  apply Subtype.ext
  show (normChain C n x.1.1).1 = c.1.1
  rw [norm_val, hc]
  refine Eq.trans ?_ (fixed_nsmul_val C n G.order x.1).symm
  have hx : ∀ g, (C.act g n).toFun x.1.1 = x.1.1 := x.1.2
  simp [hx]

theorem hfn_val {G : FiniteGroup} (C : GChainComplex G) (n : ℕ) (z : HomologyFixed C n) :
    ∀ k, (homologyFixedNsmul C n k z).1 = homologyNsmul C.toChainComplex n k z.1
  | 0 => rfl
  | k + 1 => by
      show homologyAdd _ n (homologyFixedNsmul C n k z).1 z.1 = homologyAdd _ n _ z.1
      rw [hfn_val C n z k]

theorem part1b {G : FiniteGroup} (C : GChainComplex G) (n : ℕ) (z : HomologyFixed C n) :
    inclHomology C n (transferHomology C n z) = homologyFixedNsmul C n G.order z := by
  obtain ⟨q, hq⟩ := z
  obtain ⟨x, rfl⟩ := mk_surj q
  apply Subtype.ext
  refine Eq.trans ?_ (hfn_val C n _ G.order).symm
  obtain ⟨c, hc, h⟩ := nsmul_mk C.toChainComplex n x G.order
  rw [h]
  refine (mk_eq_iff _ _ _ _).mpr ?_
  have hb : ∀ g, ∃ b, (C.d n).toFun b = (C.act g n).toFun x.1 + -x.1 := by
    intro g
    have := hq g
    exact (mk_eq_iff _ _ _ _).mp this
  choose b hb using hb
  refine ⟨∑ g, b g, ?_⟩
  rw [← toAH_apply, map_sum]
  simp only [toAH_apply, hb]
  rw [norm_val, hc, Finset.sum_add_distrib]
  simp


theorem act_nsmul {G : FiniteGroup} (C : GChainComplex G) (g : Fin G.order) (n m : ℕ)
    (a : (C.obj n).Carrier) : (C.act g n).toFun (m • a) = m • (C.act g n).toFun a :=
  map_nsmul (toAH (C.act g n)) m a

theorem d_nsmul (C : ChainComplex) (n m : ℕ) (a : (C.obj (n + 1)).Carrier) :
    (C.d n).toFun (m • a) = m • (C.d n).toFun a := map_nsmul (toAH (C.d n)) m a

theorem d_sub (C : ChainComplex) (n : ℕ) (a b : (C.obj (n + 1)).Carrier) :
    (C.d n).toFun (a + -b) = (C.d n).toFun a + -(C.d n).toFun b := by
  rw [← toAH_apply, map_add, map_neg]; rfl

theorem part1c {G : FiniteGroup} (C : GChainComplex G) (n : ℕ)
    (hb : ∀ k, Function.Bijective (nsmul (C.obj k) G.order)) :
    Function.Bijective (inclHomology C n) := by
  set m := G.order
  have hinj : ∀ k (a b : (C.obj k).Carrier), m • a = m • b → a = b := by
    intro k a b h
    apply (hb k).1
    rw [nsmul_eq, nsmul_eq]; exact h
  have hsurj : ∀ k (a : (C.obj k).Carrier), ∃ a', m • a' = a := by
    intro k a
    obtain ⟨a', h⟩ := (hb k).2 a
    exact ⟨a', by rw [← nsmul_eq]; exact h⟩
  have hdesc : ∀ k (a : (C.obj k).Carrier), (∀ g, (C.act g k).toFun (m • a) = m • a) →
      ∀ g, (C.act g k).toFun a = a := by
    intro k a h g
    apply hinj
    rw [← act_nsmul]; exact h g
  -- injectivity of nsmul on H(C^G)
  have hNinj : ∀ y1 y2 : Homology (fixedComplex C) n,
      homologyNsmul (fixedComplex C) n m y1 = homologyNsmul (fixedComplex C) n m y2 → y1 = y2 := by
    intro y1 y2 h
    obtain ⟨x1, rfl⟩ := mk_surj y1
    obtain ⟨x2, rfl⟩ := mk_surj y2
    obtain ⟨c1, hc1, h1⟩ := nsmul_mk (fixedComplex C) n x1 m
    obtain ⟨c2, hc2, h2⟩ := nsmul_mk (fixedComplex C) n x2 m
    rw [h1, h2, mk_eq_iff] at h
    obtain ⟨b, hb⟩ := h
    have hbv : (C.d n).toFun b.1 = c1.1.1 + -c2.1.1 := congrArg Subtype.val hb
    obtain ⟨b', hb'⟩ := hsurj (n + 1) b.1
    have hfix : ∀ g, (C.act g (n + 1)).toFun b' = b' := by
      apply hdesc; rw [hb']; exact b.2
    refine (mk_eq_iff _ _ _ _).mpr ⟨⟨b', hfix⟩, Subtype.ext ?_⟩
    show (C.d n).toFun b' = x1.1.1 + -x2.1.1
    apply hinj
    rw [← d_nsmul, hb', hbv]
    have e1 : c1.1.1 = m • x1.1.1 := by rw [hc1]; exact fixed_nsmul_val C n m x1.1
    have e2 : c2.1.1 = m • x2.1.1 := by rw [hc2]; exact fixed_nsmul_val C n m x2.1
    rw [e1, e2, smul_add, smul_neg]
  constructor
  · intro y1 y2 h
    apply hNinj
    rw [← part1a, ← part1a, h]
  · intro z
    obtain ⟨q, hq⟩ := z
    obtain ⟨x, rfl⟩ := mk_surj q
    obtain ⟨a, ha⟩ := hsurj n x.1
    have hcyc : IsCycle C.toChainComplex n a := by
      cases n with
      | zero => trivial
      | succ k =>
        have hx : (C.d k).toFun x.1 = 0 := x.2
        show (C.d k).toFun a = 0
        apply hinj
        rw [← d_nsmul, ha, hx, smul_zero]
    have hfixa : ∀ g, actHomology C g n (mkHomology C.toChainComplex n ⟨a, hcyc⟩) =
        mkHomology C.toChainComplex n ⟨a, hcyc⟩ := by
      intro g
      obtain ⟨b, hb⟩ := (mk_eq_iff _ _ _ _).mp (hq g)
      obtain ⟨b', hb'⟩ := hsurj (n + 1) b
      refine (mk_eq_iff _ _ _ _).mpr ⟨b', ?_⟩
      show (C.d n).toFun b' = (C.act g n).toFun a + -a
      apply hinj
      rw [← d_nsmul, hb', hb]
      show (C.act g n).toFun x.1 + -x.1 = _
      rw [smul_add, smul_neg, ← act_nsmul, ha]
    refine ⟨transferHomology C n ⟨mkHomology C.toChainComplex n ⟨a, hcyc⟩, hfixa⟩, ?_⟩
    refine (part1b C n _).trans ?_
    apply Subtype.ext
    refine Eq.trans (hfn_val C n _ m) ?_
    obtain ⟨c, hc, h⟩ := nsmul_mk C.toChainComplex n ⟨a, hcyc⟩ m
    refine h.trans (mk_congr _ _ _ _ ?_)
    rw [hc]; exact ha


section FA
variable {α : Type} [DecidableEq α]

noncomputable def lToF (L : List (ℤ × α)) : α →₀ ℤ := (L.map fun p => Finsupp.single p.2 p.1).sum

theorem lToF_apply (L : List (ℤ × α)) (a : α) : lToF L a = listCoeff L a := by
  induction L with
  | nil => simp [lToF, listCoeff]
  | cons p L ih =>
    obtain ⟨c, x⟩ := p
    simp only [lToF, List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.single_apply] at ih ⊢
    rw [ih]; rfl

theorem lToF_append (L1 L2 : List (ℤ × α)) : lToF (L1 ++ L2) = lToF L1 + lToF L2 := by
  simp [lToF]

noncomputable def toF : (freeAbGroup α).Carrier → α →₀ ℤ :=
  Quotient.lift lToF (fun L1 L2 h => Finsupp.ext fun a => by
    rw [lToF_apply, lToF_apply]; exact h a)

theorem toF_mk (L : List (ℤ × α)) : toF (Quotient.mk (freeAbSetoid α) L : FreeAb α) = lToF L := rfl

theorem toF_inj : Function.Injective (toF (α := α)) := by
  intro x y h
  obtain ⟨L1, rfl⟩ := Quotient.exists_rep (s := freeAbSetoid α) x
  obtain ⟨L2, rfl⟩ := Quotient.exists_rep (s := freeAbSetoid α) y
  apply Quotient.sound
  intro a
  have := congrArg (fun F => F a) h
  simp only [toF_mk, lToF_apply] at this
  exact this

theorem toF_add (x y : (freeAbGroup α).Carrier) : toF (x + y) = toF x + toF y := by
  obtain ⟨L1, rfl⟩ := Quotient.exists_rep (s := freeAbSetoid α) x
  obtain ⟨L2, rfl⟩ := Quotient.exists_rep (s := freeAbSetoid α) y
  exact lToF_append L1 L2

theorem toF_add' (x y : (freeAbGroup α).Carrier) : toF ((freeAbGroup α).add x y) = toF x + toF y :=
  toF_add x y

noncomputable def toFAH : (freeAbGroup α).Carrier →+ (α →₀ ℤ) where
  toFun := toF
  map_zero' := by
    have h := toF_add (α := α) 0 0
    rw [add_zero] at h
    simpa using h
  map_add' := toF_add

theorem toF_surj : Function.Surjective (toF (α := α)) := by
  intro F
  induction F using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero (toFAH (α := α))⟩
  | add f g hf hg =>
    obtain ⟨x, rfl⟩ := hf
    obtain ⟨y, rfl⟩ := hg
    exact ⟨x + y, toF_add x y⟩
  | single a c =>
    refine ⟨(Quotient.mk (freeAbSetoid α) [(c, a)] : FreeAb α), ?_⟩
    simp [toF_mk, lToF]

noncomputable def toFE : (freeAbGroup α).Carrier ≃+ (α →₀ ℤ) :=
  AddEquiv.ofBijective toFAH ⟨toF_inj, toF_surj⟩

theorem toFE_apply (x : (freeAbGroup α).Carrier) : toFE x = toF x := rfl

theorem toF_neg (x : (freeAbGroup α).Carrier) : toF (-x) = - toF x := map_neg toFAH x

theorem toF_zero : toF (0 : (freeAbGroup α).Carrier) = 0 := map_zero toFAH

def gen (a : α) : (freeAbGroup α).Carrier := freeAbGen a

theorem toF_gen (a : α) : toF (gen a) = Finsupp.single a 1 := by
  simp [gen, freeAbGen, toF_mk, lToF]

theorem toF_map {β : Type} [DecidableEq β] (f : α → β) (x : (freeAbGroup α).Carrier) :
    toF ((freeAbMap f).toFun x) = Finsupp.mapDomain f (toF x) := by
  obtain ⟨L, rfl⟩ := Quotient.exists_rep (s := freeAbSetoid α) x
  show lToF (L.map (fun p => (p.1, f p.2))) = Finsupp.mapDomain f (lToF L)
  induction L with
  | nil => simp [lToF]
  | cons p L ih =>
    simp only [lToF, List.map_cons, List.sum_cons] at ih ⊢
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, ih]

theorem toF_finSum (n : ℕ) (f : Fin n → (freeAbGroup α).Carrier) :
    toF (finSum (freeAbGroup α) n f) = ∑ i, toF (f i) := by
  rw [finSum_eq]; exact map_sum toFAH f _

theorem toF_signAct (k : ℕ) (x : (freeAbGroup α).Carrier) :
    toF (signAct (freeAbGroup α) k x) = if k % 2 = 0 then toF x else - toF x := by
  unfold signAct
  split_ifs
  · rfl
  · exact toF_neg x

end FA

section HE
variable {C D : ChainComplex}

def cmap (φ : ∀ k, (C.obj k).Carrier →+ (D.obj k).Carrier)
    (hφ : ∀ k x, (D.d k).toFun (φ (k + 1) x) = φ k ((C.d k).toFun x)) : ∀ n, Cycle C n → Cycle D n
  | 0, x => ⟨φ 0 x.1, trivial⟩
  | k + 1, x => ⟨φ (k + 1) x.1, by
      show (D.d k).toFun _ = 0
      rw [hφ]
      have : (C.d k).toFun x.1 = 0 := x.2
      rw [this, map_zero]⟩

theorem cmap_val (φ : ∀ k, (C.obj k).Carrier →+ (D.obj k).Carrier)
    (hφ : ∀ k x, (D.d k).toFun (φ (k + 1) x) = φ k ((C.d k).toFun x)) (n : ℕ) (x : Cycle C n) :
    (cmap φ hφ n x).1 = φ n x.1 := by cases n <;> rfl

def hmap (φ : ∀ k, (C.obj k).Carrier →+ (D.obj k).Carrier)
    (hφ : ∀ k x, (D.d k).toFun (φ (k + 1) x) = φ k ((C.d k).toFun x)) (n : ℕ) :
    Homology C n → Homology D n :=
  Quotient.lift (fun x => mkHomology D n (cmap φ hφ n x)) (fun x y h => by
    obtain ⟨b, hb⟩ := (mk_eq_iff C n x y).mp (Quotient.sound h)
    refine (mk_eq_iff _ _ _ _).mpr ⟨φ (n + 1) b, ?_⟩
    rw [hφ, cmap_val, cmap_val, hb, map_add, map_neg])

theorem hmap_mk (φ : ∀ k, (C.obj k).Carrier →+ (D.obj k).Carrier)
    (hφ : ∀ k x, (D.d k).toFun (φ (k + 1) x) = φ k ((C.d k).toFun x)) (n : ℕ) (x : Cycle C n) :
    hmap φ hφ n (mkHomology C n x) = mkHomology D n (cmap φ hφ n x) := rfl

theorem homEquiv (n : ℕ) (φ : ∀ k, (C.obj k).Carrier ≃+ (D.obj k).Carrier)
    (hφ : ∀ k x, (D.d k).toFun (φ (k + 1) x) = φ k ((C.d k).toFun x)) :
    ∃ e : Homology C n ≃ Homology D n,
      ∀ x y, e (homologyAdd C n x y) = homologyAdd D n (e x) (e y) := by
  have hψ : ∀ k y, (C.d k).toFun ((φ (k + 1)).symm y) = (φ k).symm ((D.d k).toFun y) := by
    intro k y
    apply (φ k).injective
    rw [AddEquiv.apply_symm_apply, ← hφ, AddEquiv.apply_symm_apply]
  let f := hmap (fun k => (φ k).toAddMonoidHom) hφ n
  let g := hmap (fun k => (φ k).symm.toAddMonoidHom) hψ n
  refine ⟨⟨f, g, ?_, ?_⟩, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := mk_surj y
    show mkHomology C n (cmap _ _ n (cmap _ _ n x)) = _
    apply mk_congr
    refine (cmap_val _ _ n _).trans ?_
    refine (congrArg _ (cmap_val _ _ n x)).trans ?_
    exact (φ n).symm_apply_apply x.1
  · intro y
    obtain ⟨x, rfl⟩ := mk_surj y
    show mkHomology D n (cmap _ _ n (cmap _ _ n x)) = _
    apply mk_congr
    refine (cmap_val _ _ n _).trans ?_
    refine (congrArg _ (cmap_val _ _ n x)).trans ?_
    exact (φ n).apply_symm_apply x.1
  · intro y1 y2
    obtain ⟨x1, rfl⟩ := mk_surj y1
    obtain ⟨x2, rfl⟩ := mk_surj y2
    show mkHomology D n (cmap _ _ n (cycleAdd C n x1 x2)) =
      mkHomology D n (cycleAdd D n (cmap _ _ n x1) (cmap _ _ n x2))
    apply mk_congr
    have e1 : ∀ (E : ChainComplex) (a b : Cycle E n), (cycleAdd E n a b).1 = a.1 + b.1 := by
      intro E a b; cases n <;> rfl
    refine (cmap_val _ _ n _).trans ?_
    rw [e1, e1]
    refine (map_add (φ n) _ _).trans ?_
    exact congrArg₂ (· + ·) (cmap_val (fun k => (φ k).toAddMonoidHom) hφ n x1).symm
      (cmap_val (fun k => (φ k).toAddMonoidHom) hφ n x2).symm

end HE

section P2
variable {G : FiniteGroup}

theorem g_mul_inv (g : Fin G.order) : G.mul g (G.inv g) = G.one := by
  have h1 := G.inv_mul_cancel (G.inv g)
  calc G.mul g (G.inv g) = G.mul G.one (G.mul g (G.inv g)) := (G.one_mul _).symm
    _ = G.mul (G.mul (G.inv (G.inv g)) (G.inv g)) (G.mul g (G.inv g)) := by rw [h1]
    _ = G.mul (G.inv (G.inv g)) (G.mul (G.mul (G.inv g) g) (G.inv g)) := by
        simp only [G.mul_assoc]
    _ = G.one := by rw [G.inv_mul_cancel, G.one_mul, h1]

variable (S : GSimplicialSet G)

theorem act_inv_act (k : ℕ) (g : Fin G.order) (x : S.simplex k) :
    S.act (G.inv g) k (S.act g k x) = x := by
  rw [← S.act_mul, G.inv_mul_cancel, S.act_one]

theorem act_injective (k : ℕ) (g : Fin G.order) : Function.Injective (S.act g k) := by
  intro x y h
  rw [← act_inv_act S k g x, h, act_inv_act]

theorem act_uniq (hfree : IsFreeAction S) (k : ℕ) (g h : Fin G.order) (x : S.simplex k)
    (e : S.act g k x = S.act h k x) : g = h := by
  have h2 : S.act (G.mul (G.inv h) g) k x = x := by
    rw [S.act_mul, e, act_inv_act]
  have h3 := hfree k x _ h2
  calc g = G.mul G.one g := (G.one_mul g).symm
    _ = G.mul (G.mul h (G.inv h)) g := by rw [g_mul_inv]
    _ = G.mul h (G.mul (G.inv h) g) := G.mul_assoc _ _ _
    _ = h := by rw [h3, G.mul_one]

noncomputable def Nv (k : ℕ) (x : S.simplex k) : S.simplex k →₀ ℤ :=
  ∑ g : Fin G.order, Finsupp.single (S.act g k x) 1

open Classical in
theorem Nv_apply (hfree : IsFreeAction S) (k : ℕ) (x y : S.simplex k) :
    Nv S k x y = if (∃ g, S.act g k x = y) then 1 else 0 := by
  unfold Nv
  rw [Finsupp.finsetSum_apply]
  split_ifs with h
  · obtain ⟨g0, hg0⟩ := h
    have : ∀ g, (Finsupp.single (S.act g k x) (1 : ℤ)) y = if g = g0 then 1 else 0 := by
      intro g
      rw [Finsupp.single_apply]
      by_cases hg : g = g0
      · subst hg; simp [hg0]
      · have : S.act g k x ≠ y := fun e => hg (act_uniq S hfree k g g0 x (e.trans hg0.symm))
        simp [this, hg]
    simp_rw [this]
    simp
  · apply Finset.sum_eq_zero
    intro g _
    rw [Finsupp.single_apply, if_neg]
    exact fun e => h ⟨g, e⟩

def piO (k : ℕ) (x : S.simplex k) : Orbit S k := Quotient.mk (orbitSetoid S k) x

noncomputable def repO (k : ℕ) (o : Orbit S k) : S.simplex k := Quotient.out (s := orbitSetoid S k) o

theorem pi_rep (k : ℕ) (o : Orbit S k) : piO S k (repO S k o) = o := Quotient.out_eq (s := orbitSetoid S k) o

theorem pi_eq_iff (k : ℕ) (x y : S.simplex k) : piO S k x = piO S k y ↔ ∃ g, S.act g k x = y :=
  Quotient.eq (r := orbitSetoid S k)

open Classical in
theorem Nv_apply' (hfree : IsFreeAction S) (k : ℕ) (x y : S.simplex k) :
    Nv S k x y = if piO S k x = piO S k y then 1 else 0 := by
  classical
  rw [Nv_apply S hfree]
  simp only [pi_eq_iff]

noncomputable def Phi (k : ℕ) : (Orbit S k →₀ ℤ) →ₗ[ℤ] (S.simplex k →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun o => Nv S k (repO S k o))

theorem Phi_apply (hfree : IsFreeAction S) (k : ℕ) (F : Orbit S k →₀ ℤ) (y : S.simplex k) :
    Phi S k F y = F (piO S k y) := by
  classical
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single o c =>
    simp only [Phi, Finsupp.linearCombination_single, Finsupp.smul_apply]
    rw [Nv_apply' S hfree, pi_rep, Finsupp.single_apply, smul_eq_mul]
    split_ifs <;> simp_all

theorem act_act_inv (k : ℕ) (g : Fin G.order) (x : S.simplex k) :
    S.act g k (S.act (G.inv g) k x) = x := by
  rw [← S.act_mul, g_mul_inv, S.act_one]

theorem pi_act (k : ℕ) (g : Fin G.order) (x : S.simplex k) : piO S k (S.act g k x) = piO S k x :=
  ((pi_eq_iff S k x _).mpr ⟨g, rfl⟩).symm

theorem Phi_fixed (hfree : IsFreeAction S) (k : ℕ) (g : Fin G.order) (F : Orbit S k →₀ ℤ) :
    Finsupp.mapDomain (S.act g k) (Phi S k F) = Phi S k F := by
  ext y
  rw [← act_act_inv S k g y, Finsupp.mapDomain_apply (act_injective S k g), Phi_apply S hfree,
    Phi_apply S hfree, act_act_inv, pi_act]

theorem Nv_face (k : ℕ) (i : Fin (k + 2)) (x : S.simplex (k + 1)) :
    Finsupp.mapDomain (S.face k i) (Nv S (k + 1) x) = Nv S k (S.face k i x) := by
  unfold Nv
  rw [Finsupp.mapDomain_finsetSum]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finsupp.mapDomain_single, S.act_face]

theorem Nv_congr (hfree : IsFreeAction S) (k : ℕ) (x y : S.simplex k) (h : piO S k x = piO S k y) :
    Nv S k x = Nv S k y := by
  ext z
  rw [Nv_apply' S hfree, Nv_apply' S hfree, h]

def qface (k : ℕ) (i : Fin (k + 2)) : Orbit S (k + 1) → Orbit S k := (quotientSimplicialSet S).face k i

theorem Phi_face (hfree : IsFreeAction S) (k : ℕ) (i : Fin (k + 2)) (F : Orbit S (k + 1) →₀ ℤ) :
    Finsupp.mapDomain (S.face k i) (Phi S (k + 1) F) =
      Phi S k (Finsupp.mapDomain (qface S k i) F) := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.mapDomain_add, hf, hg, Finsupp.mapDomain_add, map_add]
  | single o c =>
    simp only [Phi, Finsupp.linearCombination_single, Finsupp.mapDomain_single]
    rw [Finsupp.mapDomain_smul, Nv_face]
    congr 1
    apply Nv_congr S hfree
    rw [pi_rep]
    conv_rhs => rw [← pi_rep S (k + 1) o]
    rfl

theorem tF_d (S' : GSimplicialSet G) (k : ℕ) (x : (@freeAbGroup (S'.simplex (k + 1)) (S'.dec (k + 1))).Carrier) :
    @toF _ (S'.dec k) (((simplicialGChain S').d k).toFun x) =
      ∑ i : Fin (k + 2), (if i.val % 2 = 0 then Finsupp.mapDomain (S'.face k i) (@toF _ (S'.dec (k + 1)) x)
        else - Finsupp.mapDomain (S'.face k i) (@toF _ (S'.dec (k + 1)) x)) := by
  letI := S'.dec k
  letI := S'.dec (k + 1)
  show toF (finSum (freeAbGroup (S'.simplex k)) (k + 2)
    (fun i => signAct (freeAbGroup (S'.simplex k)) i.val ((freeAbMap (S'.face k i)).toFun x))) = _
  rw [toF_finSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [toF_signAct, toF_map]

noncomputable def tS (k : ℕ) : ((simplicialGChain S).obj k).Carrier → S.simplex k →₀ ℤ :=
  @toF (S.simplex k) (S.dec k)

noncomputable def tQ (k : ℕ) : ((simplicialGChain (quotientSimplicialSet S)).obj k).Carrier →
    Orbit S k →₀ ℤ :=
  @toF (Orbit S k) (orbitDecEq S k)

theorem tS_inj (k : ℕ) : Function.Injective (tS S k) := @toF_inj _ (S.dec k)
theorem tQ_inj (k : ℕ) : Function.Injective (tQ S k) := @toF_inj _ (orbitDecEq S k)

theorem tS_add (k : ℕ) (a b : ((simplicialGChain S).obj k).Carrier) :
    tS S k (a + b) = tS S k a + tS S k b := @toF_add _ (S.dec k) a b

theorem tQ_add (k : ℕ) (a b : ((simplicialGChain (quotientSimplicialSet S)).obj k).Carrier) :
    tQ S k (a + b) = tQ S k a + tQ S k b := @toF_add _ (orbitDecEq S k) a b

theorem Phi_inj (hfree : IsFreeAction S) (k : ℕ) : Function.Injective (Phi S k) := by
  intro F F' h
  ext o
  have := congrArg (fun v => v (repO S k o)) h
  simp only [Phi_apply S hfree, pi_rep] at this
  exact this

noncomputable def psi (hfree : IsFreeAction S) (k : ℕ)
    (q : ((simplicialGChain (quotientSimplicialSet S)).obj k).Carrier) :
    ((fixedComplex (simplicialGChain S)).obj k).Carrier :=
  ⟨(@toFE (S.simplex k) (S.dec k)).symm (Phi S k (tQ S k q)), fun g => by
    letI := S.dec k
    show (freeAbMap (S.act g k)).toFun _ = _
    apply toF_inj
    rw [toF_map, ← toFE_apply, AddEquiv.apply_symm_apply]
    exact Phi_fixed S hfree k g _⟩

theorem psi_val (hfree : IsFreeAction S) (k : ℕ)
    (q : ((simplicialGChain (quotientSimplicialSet S)).obj k).Carrier) :
    tS S k (psi S hfree k q).1 = Phi S k (tQ S k q) :=
  (@toFE (S.simplex k) (S.dec k)).apply_symm_apply _

noncomputable def psiAH (hfree : IsFreeAction S) (k : ℕ) :
    ((simplicialGChain (quotientSimplicialSet S)).obj k).Carrier →+
      ((fixedComplex (simplicialGChain S)).obj k).Carrier where
  toFun := psi S hfree k
  map_zero' := by
    apply Subtype.ext
    apply tS_inj
    show tS S k (psi S hfree k 0).1 = tS S k 0
    rw [psi_val]
    have h1 := tQ_add S k 0 0
    have h2 := tS_add S k 0 0
    rw [add_zero] at h1 h2
    have e1 : tQ S k 0 = 0 := by simpa using h1
    have e2 : tS S k 0 = 0 := by simpa using h2
    rw [e1, e2, map_zero]
  map_add' := fun a b => by
    apply Subtype.ext
    apply tS_inj
    show tS S k (psi S hfree k (a + b)).1 = tS S k ((psi S hfree k a).1 + (psi S hfree k b).1)
    rw [psi_val, tS_add, psi_val, psi_val, tQ_add, map_add]

theorem psi_bij (hfree : IsFreeAction S) (k : ℕ) : Function.Bijective (psiAH S hfree k) := by
  constructor
  · intro a b h
    have h' : tS S k (psi S hfree k a).1 = tS S k (psi S hfree k b).1 :=
      congrArg (fun y => tS S k (Subtype.val y)) h
    rw [psi_val, psi_val] at h'
    exact tQ_inj S k (Phi_inj S hfree k h')
  · intro y
    classical
    obtain ⟨v, hv⟩ : ∃ v, v = tS S k y.1 := ⟨_, rfl⟩
    have hfix : ∀ g x, v (S.act g k x) = v x := by
      intro g x
      have h1 : Finsupp.mapDomain (S.act g k) v = v := by
        have h2 := congrArg (tS S k) (y.2 g)
        have h3 : tS S k (((simplicialGChain S).act g k).toFun y.1) =
            Finsupp.mapDomain (S.act g k) (tS S k y.1) := @toF_map _ (S.dec k) _ (S.dec k) (S.act g k) y.1
        rw [hv]
        exact h3.symm.trans h2
      have := Finsupp.mapDomain_apply (act_injective S k g) v x
      rw [h1] at this
      exact this
    have hfin : (Function.support (fun o => v (repO S k o))).Finite := by
      apply Set.Finite.subset ((v.support.finite_toSet).image (piO S k))
      intro o ho
      refine ⟨repO S k o, ?_, pi_rep S k o⟩
      simpa using ho
    let F : Orbit S k →₀ ℤ := Finsupp.ofSupportFinite _ hfin
    have hF : Phi S k F = v := by
      ext x
      rw [Phi_apply S hfree]
      show v (repO S k (piO S k x)) = v x
      obtain ⟨g, hg⟩ := (pi_eq_iff S k _ _).mp (pi_rep S k (piO S k x))
      conv_rhs => rw [← hg]
      rw [hfix]
    refine ⟨(@toFE (Orbit S k) (orbitDecEq S k)).symm F, ?_⟩
    apply Subtype.ext
    apply tS_inj
    refine (psi_val S hfree k _).trans ?_
    show Phi S k ((@toFE (Orbit S k) (orbitDecEq S k)) ((@toFE (Orbit S k) (orbitDecEq S k)).symm F)) = _
    rw [AddEquiv.apply_symm_apply, hF, hv]

theorem psi_d (hfree : IsFreeAction S) (k : ℕ)
    (q : ((simplicialGChain (quotientSimplicialSet S)).obj (k + 1)).Carrier) :
    ((fixedComplex (simplicialGChain S)).d k).toFun (psiAH S hfree (k + 1) q) =
      psiAH S hfree k (((simplicialGChain (quotientSimplicialSet S)).d k).toFun q) := by
  apply Subtype.ext
  apply tS_inj
  show tS S k (((simplicialGChain S).d k).toFun (psi S hfree (k + 1) q).1) =
    tS S k (psi S hfree k _).1
  rw [psi_val]
  have e1 := tF_d S k (psi S hfree (k + 1) q).1
  have e2 := tF_d (quotientSimplicialSet S) k q
  have e1' : tS S k (((simplicialGChain S).d k).toFun (psi S hfree (k + 1) q).1) = _ := e1
  have e2' : tQ S k (((simplicialGChain (quotientSimplicialSet S)).d k).toFun q) = _ := e2
  rw [e1', e2']
  refine Eq.trans ?_ (map_sum (Phi S k) _ _).symm
  apply Finset.sum_congr rfl
  intro i _
  have h3 : @toF _ (S.dec (k + 1)) (psi S hfree (k + 1) q).1 = Phi S (k + 1) (tQ S (k + 1) q) :=
    psi_val S hfree (k + 1) q
  rw [h3, Phi_face S hfree]
  split_ifs
  · rfl
  · exact (map_neg (Phi S k) _).symm

theorem part2 (hfree : IsFreeAction S) (n : ℕ) :
    ∃ e : Homology (fixedComplex (simplicialGChain S)) n ≃
        Homology (simplicialGChain (quotientSimplicialSet S)).toChainComplex n,
      ∀ x y, e (homologyAdd (fixedComplex (simplicialGChain S)) n x y) =
        homologyAdd (simplicialGChain (quotientSimplicialSet S)).toChainComplex n (e x) (e y) := by
  obtain ⟨e, he⟩ := homEquiv (C := (simplicialGChain (quotientSimplicialSet S)).toChainComplex)
    (D := fixedComplex (simplicialGChain S)) n
    (fun k => AddEquiv.ofBijective (psiAH S hfree k) (psi_bij S hfree k))
    (fun k x => psi_d S hfree k x)
  refine ⟨e.symm, fun x y => ?_⟩
  apply e.injective
  rw [he, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end P2

section P3
abbrev G2 : FiniteGroup where
  order := 2
  order_pos := by decide
  mul := fun a b => a + b
  one := 0
  inv := fun a => a
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide

def simA : ℕ → Type
  | 0 => Fin 2
  | _ + 1 => Empty

def decA : ∀ n, DecidableEq (simA n)
  | 0 => instDecidableEqFin 2
  | _ + 1 => fun a _ => Empty.elim a

def actA : Fin 2 → ∀ n, simA n → simA n
  | g, 0, x => (show Fin 2 from x) + g
  | _, _ + 1, x => x

def SA : GSimplicialSet G2 where
  simplex := simA
  dec := decA
  face := fun _ _ x => Empty.elim x
  face_face := fun _ _ _ x => Empty.elim x
  act := actA
  act_one := fun n x => by
    cases n with
    | zero => exact add_zero (show Fin 2 from x)
    | succ n => rfl
  act_mul := fun g h n x => by
    cases n with
    | zero =>
      show (show Fin 2 from x) + ((show Fin 2 from g) + (show Fin 2 from h)) =
        ((show Fin 2 from x) + (show Fin 2 from h)) + (show Fin 2 from g)
      generalize (show Fin 2 from x) = a
      generalize (show Fin 2 from g) = b
      generalize (show Fin 2 from h) = c
      revert a b c; decide
    | succ n => rfl
  act_face := fun _ _ _ x => Empty.elim x

theorem SA_free : IsFreeAction SA := by
  intro n x g h
  cases n with
  | zero =>
    have h' : (show Fin 2 from x) + (show Fin 2 from g) = (show Fin 2 from x) := h
    show (show Fin 2 from g) = (0 : Fin 2)
    generalize (show Fin 2 from x) = a at h'
    generalize (show Fin 2 from g) = b at h' ⊢
    revert a b; decide
  | succ n => exact Empty.elim x


instance : IsEmpty ((fixedSimplicialSet SA).simplex 0) := ⟨fun x => by
  obtain ⟨x, hx⟩ := x
  have h := hx (show Fin G2.order from (1 : Fin 2))
  have h' : (show Fin 2 from x) + 1 = (show Fin 2 from x) := h
  generalize (show Fin 2 from x) = a at h'
  revert a; decide⟩

theorem zero_of_empty {α : Type} [DecidableEq α] [IsEmpty α] (x : (freeAbGroup α).Carrier) : x = 0 := by
  apply toF_inj
  rw [toF_zero]
  exact Subsingleton.elim _ _

theorem mapDomain_fin2 {β : Type} (f : Fin 2 → β) (v : Fin 2 →₀ ℤ) :
    Finsupp.mapDomain f v = Finsupp.single (f 0) (v 0) + Finsupp.single (f 1) (v 1) := by
  have : v = Finsupp.single 0 (v 0) + Finsupp.single 1 (v 1) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [this]
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]

def yA : (fixedObj (simplicialGChain SA) 0).Carrier :=
  ⟨(gen (0 : Fin 2) + gen 1 : (freeAbGroup (Fin 2)).Carrier), fun g => by
    apply @toF_inj (Fin 2) _
    obtain ⟨b, hb⟩ : ∃ b : Fin 2, (fun x : Fin 2 => x + b) = SA.act g 0 := ⟨show Fin 2 from g, rfl⟩
    have e : ((simplicialGChain SA).act g 0).toFun = (@freeAbMap (Fin 2) (Fin 2) _ _ (fun x => x + b)).toFun := by
      rw [hb]; rfl
    rw [e, toF_map, toF_add, toF_gen, toF_gen, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single]
    fin_cases b
    · simp
    · simp [add_comm]⟩

theorem part3a_key (c : Cycle (fixedComplex (simplicialGChain SA)) 0)
    (hc : tS SA 0 c.1.1 = 0) :
    mkHomology (fixedComplex (simplicialGChain SA)) 0 c ≠
      mkHomology (fixedComplex (simplicialGChain SA)) 0 ⟨yA, trivial⟩ := by
  intro h
  obtain ⟨b, hb⟩ := (mk_eq_iff _ _ _ _).mp h
  have hb1 : ((simplicialGChain SA).d 0).toFun b.1 = c.1.1 + -yA.1 := congrArg Subtype.val hb
  have hb0 : b.1 = 0 := @zero_of_empty Empty (decA 1) _ b.1
  have h2 := congrArg (tS SA 0) hb1
  rw [hb0, ← toAH_apply, map_zero, tS_add] at h2
  have h3 : (tS SA 0 (-yA.1) : Fin 2 →₀ ℤ) = - (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) := by
    show @toF (Fin 2) _ (-((gen (0 : Fin 2) + gen 1 : (freeAbGroup (Fin 2)).Carrier))) = _
    rw [toF_neg, toF_add, toF_gen, toF_gen]
    rfl
  have h5 : tS SA 0 (0 : ((simplicialGChain SA).obj 0).Carrier) = 0 := @toF_zero (Fin 2) _
  rw [hc, h3, h5] at h2
  have h6 : (0 : Fin 2 →₀ ℤ) = 0 + -(Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) := h2
  have h4 := congrArg (fun v : Fin 2 →₀ ℤ => v 0) h6
  simp at h4

theorem part3a : ∃ (G : FiniteGroup) (S : GSimplicialSet G),
      G.order = 2 ∧ IsFreeAction S ∧
      (∀ a : Homology (simplicialGChain (fixedSimplicialSet S)).toChainComplex 0,
        a = homologyZero (simplicialGChain (fixedSimplicialSet S)).toChainComplex 0) ∧
      ∃ y : Homology (fixedComplex (simplicialGChain S)) 0,
        y ≠ homologyZero (fixedComplex (simplicialGChain S)) 0 ∧
        ∀ a, fixedSimplicialIncl S 0 a ≠ y := by
  refine ⟨G2, SA, rfl, SA_free, ?_, mkHomology _ 0 ⟨yA, trivial⟩, ?_, ?_⟩
  · intro a
    obtain ⟨x, rfl⟩ := mk_surj a
    apply mk_congr
    exact @zero_of_empty _ ((fixedSimplicialSet SA).dec 0) _ x.1
  · intro h
    exact part3a_key (cycleZero _ 0) (@toF_zero (Fin 2) _) h.symm
  · intro a
    obtain ⟨x, rfl⟩ := mk_surj a
    obtain ⟨c, hc1, hc2⟩ : ∃ c : Cycle (fixedComplex (simplicialGChain SA)) 0,
        fixedSimplicialIncl SA 0 (mkHomology _ 0 x) = mkHomology _ 0 c ∧
        c.1.1 = (@freeAbMap _ _ ((fixedSimplicialSet SA).dec 0) (SA.dec 0)
          (fun s : (fixedSimplicialSet SA).simplex 0 =>
            (show {x : SA.simplex 0 // ∀ g, SA.act g 0 x = x} from s).1)).toFun x.1 :=
      ⟨_, rfl, rfl⟩
    rw [hc1]
    apply part3a_key
    rw [hc2]
    refine (@toF_map _ ((fixedSimplicialSet SA).dec 0) _ (SA.dec 0) _ x.1).trans ?_
    rw [@zero_of_empty _ ((fixedSimplicialSet SA).dec 0) _ x.1,
      @toF_zero _ ((fixedSimplicialSet SA).dec 0), Finsupp.mapDomain_zero]

section GenS
variable {G : FiniteGroup} (S : GSimplicialSet G)

def gS (k : ℕ) (a : S.simplex k) : ((simplicialGChain S).obj k).Carrier := @gen _ (S.dec k) a

theorem tS_gS (k : ℕ) (a : S.simplex k) : tS S k (gS S k a) = Finsupp.single a 1 := @toF_gen _ (S.dec k) a

theorem tS_neg (k : ℕ) (a : ((simplicialGChain S).obj k).Carrier) : tS S k (-a) = - tS S k a :=
  @toF_neg _ (S.dec k) a

theorem tS_zero (k : ℕ) : tS S k (0 : ((simplicialGChain S).obj k).Carrier) = 0 := @toF_zero _ (S.dec k)

theorem tS_nsmul (k m : ℕ) (a : ((simplicialGChain S).obj k).Carrier) : tS S k (m • a) = m • tS S k a :=
  map_nsmul (@toFAH _ (S.dec k)) m a

theorem tS_act (k : ℕ) (g : Fin G.order) (a : ((simplicialGChain S).obj k).Carrier) :
    tS S k (((simplicialGChain S).act g k).toFun a) = Finsupp.mapDomain (S.act g k) (tS S k a) :=
  @toF_map _ (S.dec k) _ (S.dec k) (S.act g k) a

theorem tS_d0 (a : ((simplicialGChain S).obj 1).Carrier) :
    tS S 0 (((simplicialGChain S).d 0).toFun a) =
      Finsupp.mapDomain (S.face 0 0) (tS S 1 a) - Finsupp.mapDomain (S.face 0 1) (tS S 1 a) := by
  have := tF_d S 0 a
  refine this.trans ?_
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.zero_mod, Nat.one_mod, if_true, sub_eq_add_neg]
  rfl

end GenS

abbrev simB : ℕ → Type
  | 0 => Fin 2
  | 1 => Fin 2
  | _ + 2 => Empty

def decB : ∀ n, DecidableEq (simB n)
  | 0 => instDecidableEqFin 2
  | 1 => instDecidableEqFin 2
  | _ + 2 => fun a _ => Empty.elim a

def actB : Fin 2 → ∀ n, simB n → simB n
  | g, 0, x => x + g
  | g, 1, x => x + g
  | _, _ + 2, x => x

def faceB : ∀ n, Fin (n + 2) → simB (n + 1) → simB n
  | 0, i, x => x + 1 + (⟨i.val, i.isLt⟩ : Fin 2)
  | _ + 1, _, x => Empty.elim x

abbrev SB : GSimplicialSet G2 where
  simplex := simB
  dec := decB
  face := faceB
  face_face := fun _ _ _ x => Empty.elim x
  act := actB
  act_one := fun n x => by
    match n with
    | 0 => exact add_zero (show Fin 2 from x)
    | 1 => exact add_zero (show Fin 2 from x)
    | _ + 2 => rfl
  act_mul := fun g h n x => by
    match n with
    | 0 =>
      show (show Fin 2 from x) + ((show Fin 2 from g) + (show Fin 2 from h)) =
        ((show Fin 2 from x) + (show Fin 2 from h)) + (show Fin 2 from g)
      generalize (show Fin 2 from x) = a
      generalize (show Fin 2 from g) = b
      generalize (show Fin 2 from h) = c
      revert a b c; decide
    | 1 =>
      show (show Fin 2 from x) + ((show Fin 2 from g) + (show Fin 2 from h)) =
        ((show Fin 2 from x) + (show Fin 2 from h)) + (show Fin 2 from g)
      generalize (show Fin 2 from x) = a
      generalize (show Fin 2 from g) = b
      generalize (show Fin 2 from h) = c
      revert a b c; decide
    | _ + 2 => rfl
  act_face := fun g n i x => by
    match n with
    | 0 =>
      show ((show Fin 2 from x) + (show Fin 2 from g)) + 1 + (⟨i.val, i.isLt⟩ : Fin 2) =
        ((show Fin 2 from x) + 1 + (⟨i.val, i.isLt⟩ : Fin 2)) + (show Fin 2 from g)
      generalize (show Fin 2 from x) = a
      generalize (show Fin 2 from g) = b
      generalize (⟨i.val, i.isLt⟩ : Fin 2) = c
      revert a b c; decide
    | _ + 1 => exact Empty.elim x

theorem SB_free : IsFreeAction SB := by
  intro n x g h
  match n with
  | 0 =>
    have h' : (show Fin 2 from x) + (show Fin 2 from g) = (show Fin 2 from x) := h
    show (show Fin 2 from g) = (0 : Fin 2)
    generalize (show Fin 2 from x) = a at h'
    generalize (show Fin 2 from g) = b at h' ⊢
    revert a b; decide
  | 1 =>
    have h' : (show Fin 2 from x) + (show Fin 2 from g) = (show Fin 2 from x) := h
    show (show Fin 2 from g) = (0 : Fin 2)
    generalize (show Fin 2 from x) = a at h'
    generalize (show Fin 2 from g) = b at h' ⊢
    revert a b; decide
  | _ + 2 => exact Empty.elim x

theorem SB_act0 (g : Fin 2) : SB.act g 0 = fun x : Fin 2 => x + g := rfl
theorem SB_act1 (g : Fin 2) : SB.act g 1 = fun x : Fin 2 => x + g := rfl
theorem SB_face0 : SB.face 0 0 = fun x : Fin 2 => x + 1 := by
  funext x; show x + 1 + 0 = x + 1; simp
theorem SB_face1 : SB.face 0 1 = fun x : Fin 2 => x := by
  funext x; show x + 1 + 1 = x; revert x; decide

abbrev PB := simplicialGChain SB

def zB : HomologyFixed PB 0 :=
  ⟨mkHomology PB.toChainComplex 0 ⟨gS SB 0 0, trivial⟩, fun g => by
    apply (mk_eq_iff _ _ ⟨(PB.act g 0).toFun (gS SB 0 0), trivial⟩ _).mpr
    fin_cases g
    · refine ⟨0, ?_⟩
      apply tS_inj
      show tS SB 0 ((PB.d 0).toFun 0) = tS SB 0 ((PB.act 0 0).toFun (gS SB 0 0) + -(gS SB 0 0))
      rw [tS_d0, tS_zero, tS_add, tS_act, tS_neg, tS_gS, SB_act0]
      simp
    · refine ⟨gS SB 1 0, ?_⟩
      apply tS_inj
      show tS SB 0 ((PB.d 0).toFun (gS SB 1 0)) = tS SB 0 ((PB.act 1 0).toFun (gS SB 0 0) + -(gS SB 0 0))
      rw [tS_d0, tS_add, tS_act, tS_neg, tS_gS, tS_gS, SB_act0, SB_face0, SB_face1]
      simp [sub_eq_add_neg]⟩

theorem fixed_fin2 (x : (fixedObj PB 0).Carrier) : tS SB 0 x.1 1 = tS SB 0 x.1 0 := by
  have h := congrArg (tS SB 0) (x.2 1)
  rw [tS_act, SB_act0] at h
  have h2 := Finsupp.mapDomain_apply (f := fun x : Fin 2 => x + 1) (by intro a b; simp) (tS SB 0 x.1) 0
  rw [h] at h2
  simpa using h2

theorem part3b : ∃ (G : FiniteGroup) (S : GSimplicialSet G),
      G.order = 2 ∧ IsFreeAction S ∧
      ∃ z : HomologyFixed (simplicialGChain S) 0,
        (∀ y, inclHomology (simplicialGChain S) 0 y ≠ z) ∧
        ∃ y, inclHomology (simplicialGChain S) 0 y = homologyFixedNsmul (simplicialGChain S) 0 2 z := by
  refine ⟨G2, SB, rfl, SB_free, zB, ?_, ?_⟩
  · intro y h
    obtain ⟨x, rfl⟩ := mk_surj y
    have h1 : mkHomology PB.toChainComplex 0 ⟨x.1.1, trivial⟩ =
        mkHomology PB.toChainComplex 0 ⟨gS SB 0 0, trivial⟩ := congrArg Subtype.val h
    obtain ⟨b, hb⟩ := (mk_eq_iff _ _ _ _).mp h1
    have h2 := congrArg (tS SB 0) hb
    rw [tS_d0, tS_add, tS_neg, tS_gS, SB_face0, SB_face1, mapDomain_fin2, mapDomain_fin2] at h2
    have h3 := congrArg (fun v : Fin 2 →₀ ℤ => v 0 + v 1) h2
    have hf := fixed_fin2 x.1
    simp at h3
    change tS SB 0 x.1.1 1 = tS SB 0 x.1.1 0 at hf
    omega
  · let yv : (fixedObj PB 0).Carrier := ⟨gS SB 0 0 + gS SB 0 1, fun g => by
      apply tS_inj
      rw [tS_act, tS_add, tS_gS, tS_gS, SB_act0, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
        Finsupp.mapDomain_single]
      fin_cases g
      · simp
      · simp [add_comm]⟩
    refine ⟨mkHomology (fixedComplex PB) 0 ⟨yv, trivial⟩, ?_⟩
    apply Subtype.ext
    refine Eq.trans ?_ (hfn_val PB 0 zB 2).symm
    obtain ⟨c, hc, h⟩ := nsmul_mk PB.toChainComplex 0 ⟨gS SB 0 0, trivial⟩ 2
    refine Eq.trans ?_ h.symm
    refine (mk_eq_iff _ _ ⟨yv.1, trivial⟩ _).mpr ⟨gS SB 1 0, ?_⟩
    apply tS_inj
    show tS SB 0 ((PB.d 0).toFun (gS SB 1 0)) = tS SB 0 ((gS SB 0 0 + gS SB 0 1) + -c.1)
    rw [hc, tS_d0, tS_add, tS_add, tS_neg, tS_nsmul, tS_gS, tS_gS, tS_gS, SB_face0, SB_face1]
    ext i
    fin_cases i <;> simp

def actC : Fin 2 → ∀ n, simB n → simB n
  | _, 0, x => x
  | g, 1, x => x + g
  | _, _ + 2, x => x

def faceC : ∀ n, Fin (n + 2) → simB (n + 1) → simB n
  | 0, i, _ => (⟨i.val, i.isLt⟩ : Fin 2) + 1
  | _ + 1, _, x => Empty.elim x

abbrev SC : GSimplicialSet G2 where
  simplex := simB
  dec := decB
  face := faceC
  face_face := fun _ _ _ x => Empty.elim x
  act := actC
  act_one := fun n x => by
    match n with
    | 0 => rfl
    | 1 => exact add_zero (show Fin 2 from x)
    | _ + 2 => rfl
  act_mul := fun g h n x => by
    match n with
    | 0 => rfl
    | 1 =>
      show (show Fin 2 from x) + ((show Fin 2 from g) + (show Fin 2 from h)) =
        ((show Fin 2 from x) + (show Fin 2 from h)) + (show Fin 2 from g)
      generalize (show Fin 2 from x) = a
      generalize (show Fin 2 from g) = b
      generalize (show Fin 2 from h) = c
      revert a b c; decide
    | _ + 2 => rfl
  act_face := fun g n i x => by
    match n with
    | 0 => rfl
    | _ + 1 => exact Empty.elim x

abbrev PC := simplicialGChain SC

theorem SC_act0 (g : Fin 2) : SC.act g 0 = fun x : Fin 2 => x := rfl
theorem SC_act1 (g : Fin 2) : SC.act g 1 = fun x : Fin 2 => x + g := rfl
theorem SC_face0 : SC.face 0 0 = fun _ : Fin 2 => (1 : Fin 2) := rfl
theorem SC_face1 : SC.face 0 1 = fun _ : Fin 2 => (0 : Fin 2) := rfl

theorem fixedC1 (x : (fixedObj PC 1).Carrier) : tS SC 1 x.1 1 = tS SC 1 x.1 0 := by
  have h := congrArg (tS SC 1) (x.2 1)
  rw [tS_act, SC_act1] at h
  have h2 := Finsupp.mapDomain_apply (f := fun x : Fin 2 => x + 1) (by intro a b; simp) (tS SC 1 x.1) 0
  rw [h] at h2
  simpa using h2

def bC : (fixedObj PC 1).Carrier := ⟨gS SC 1 0 + gS SC 1 1, fun g => by
  apply tS_inj
  rw [tS_act, tS_add, tS_gS, tS_gS, SC_act1, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
    Finsupp.mapDomain_single]
  fin_cases g
  · simp
  · simp [add_comm]⟩

theorem bC_d : tS SC 0 ((PC.d 0).toFun bC.1) = Finsupp.single 1 2 - Finsupp.single 0 2 := by
  show tS SC 0 ((PC.d 0).toFun (gS SC 1 0 + gS SC 1 1)) = _
  rw [tS_d0, tS_add, tS_gS, tS_gS, SC_face0, SC_face1, mapDomain_fin2, mapDomain_fin2]
  ext i
  fin_cases i <;> simp [Finsupp.single_apply] <;> norm_num

def wv : (fixedObj PC 0).Carrier := ⟨gS SC 0 1 + -gS SC 0 0, fun g => by
  apply tS_inj
  rw [tS_act, SC_act0]
  exact Finsupp.mapDomain_id⟩

instance : IsEmpty ((fixedSimplicialSet SC).simplex 1) := ⟨fun x => by
  obtain ⟨x, hx⟩ := x
  have h' : (show Fin 2 from x) + 1 = (show Fin 2 from x) := hx 1
  generalize (show Fin 2 from x) = a at h'
  revert a; decide⟩

abbrev FC := fixedSimplicialSet SC

def qC : FC.simplex 0 := ⟨(1 : Fin 2), fun _ => rfl⟩
def pC : FC.simplex 0 := ⟨(0 : Fin 2), fun _ => rfl⟩

def fvalC : FC.simplex 0 → SC.simplex 0 := fun s => s.1

def av : ((simplicialGChain FC).obj 0).Carrier :=
  gS FC 0 qC + gS FC 0 qC + -gS FC 0 pC + -gS FC 0 pC

theorem mapDomain_neg' {α β : Type} (f : α → β) (v : α →₀ ℤ) :
    Finsupp.mapDomain f (-v) = - Finsupp.mapDomain f v :=
  map_neg (Finsupp.mapDomain.addMonoidHom f) v

def imC : (PC.obj 0).Carrier := (@freeAbMap _ _ (FC.dec 0) (SC.dec 0) fvalC).toFun av

theorem part3c : ∃ (G : FiniteGroup) (S : GSimplicialSet G),
      G.order = 2 ∧
      (∃ w : Homology (fixedComplex (simplicialGChain S)) 0,
        w ≠ homologyZero (fixedComplex (simplicialGChain S)) 0 ∧
        (inclHomology (simplicialGChain S) 0 w).1 = homologyZero (simplicialGChain S).toChainComplex 0 ∧
        homologyNsmul (fixedComplex (simplicialGChain S)) 0 2 w =
          homologyZero (fixedComplex (simplicialGChain S)) 0) ∧
      (∃ a : Homology (simplicialGChain (fixedSimplicialSet S)).toChainComplex 0,
        a ≠ homologyZero (simplicialGChain (fixedSimplicialSet S)).toChainComplex 0 ∧
        fixedSimplicialIncl S 0 a = homologyZero (fixedComplex (simplicialGChain S)) 0) := by
  refine ⟨G2, SC, rfl, ⟨mkHomology (fixedComplex PC) 0 ⟨wv, trivial⟩, ?_, ?_, ?_⟩,
    ⟨mkHomology (simplicialGChain FC).toChainComplex 0 ⟨av, trivial⟩, ?_, ?_⟩⟩
  · intro h
    obtain ⟨b, hb⟩ := (mk_eq_iff _ _ _ _).mp h
    have hb1 : (PC.d 0).toFun b.1 = wv.1 + -(0 : (PC.obj 0).Carrier) := congrArg Subtype.val hb
    have h2 := congrArg (tS SC 0) hb1
    have hf := fixedC1 b
    rw [tS_d0, tS_add, tS_neg, tS_zero, SC_face0, SC_face1, mapDomain_fin2, mapDomain_fin2] at h2
    have h3 : tS SC 0 wv.1 = Finsupp.single 1 1 - Finsupp.single 0 1 := by
      show tS SC 0 (gS SC 0 1 + -gS SC 0 0) = _
      rw [tS_add, tS_neg, tS_gS, tS_gS, sub_eq_add_neg]
    rw [h3] at h2
    have h4 := congrArg (fun v : Fin 2 →₀ ℤ => v 1) h2
    simp at h4
    change tS SC 1 b.1 1 = tS SC 1 b.1 0 at hf
    omega
  · refine (mk_eq_iff _ _ ⟨wv.1, trivial⟩ _).mpr ⟨gS SC 1 0, ?_⟩
    apply tS_inj
    show tS SC 0 ((PC.d 0).toFun (gS SC 1 0)) = tS SC 0 (wv.1 + -(0 : (PC.obj 0).Carrier))
    rw [tS_d0, tS_add, tS_neg, tS_zero, tS_gS, SC_face0, SC_face1]
    show _ = tS SC 0 (gS SC 0 1 + -gS SC 0 0) + -0
    rw [tS_add, tS_neg, tS_gS, tS_gS]
    simp [sub_eq_add_neg]
  · obtain ⟨c, hc, h⟩ := nsmul_mk (fixedComplex PC) 0 ⟨wv, trivial⟩ 2
    rw [h]
    refine (mk_eq_iff _ _ _ _).mpr ⟨bC, Subtype.ext ?_⟩
    apply tS_inj
    show tS SC 0 ((PC.d 0).toFun bC.1) = tS SC 0 (c.1.1 + -(0 : (PC.obj 0).Carrier))
    have hc1 : c.1.1 = 2 • wv.1 := by rw [hc]; exact fixed_nsmul_val PC 0 2 wv
    rw [bC_d, hc1, tS_add, tS_neg, tS_zero, tS_nsmul]
    show _ = 2 • tS SC 0 (gS SC 0 1 + -gS SC 0 0) + -0
    rw [tS_add, tS_neg, tS_gS, tS_gS]
    ext i
    fin_cases i <;> simp [Finsupp.single_apply] <;> norm_num
  · intro h
    obtain ⟨b, hb⟩ := (mk_eq_iff _ _ _ _).mp h
    have hb0 : b = 0 := @zero_of_empty _ (FC.dec 1) _ b
    have h2 := congrArg (tS FC 0) hb
    rw [hb0, ← toAH_apply, map_zero] at h2
    have h3 : tS FC 0 (av + -(0 : ((simplicialGChain FC).obj 0).Carrier)) =
        tS FC 0 av := by rw [tS_add, tS_neg, tS_zero, neg_zero, add_zero]
    have h5 : tS FC 0 (0 : ((simplicialGChain FC).obj 0).Carrier) = 0 := tS_zero FC 0
    change tS FC 0 0 = tS FC 0 (av + -(0 : ((simplicialGChain FC).obj 0).Carrier)) at h2
    rw [h3, h5] at h2
    have h6 : tS FC 0 av = Finsupp.single qC 1 + Finsupp.single qC 1 + -Finsupp.single pC 1 +
        -Finsupp.single pC 1 := by simp only [av, tS_add, tS_neg, tS_gS]
    rw [h6] at h2
    have h7 := congrArg (fun v : FC.simplex 0 →₀ ℤ => v qC) h2
    have hne : pC ≠ qC := fun h => absurd (congrArg Subtype.val h) (by decide)
    simp [Finsupp.single_apply, hne] at h7
  · obtain ⟨c, hc1, hc2⟩ : ∃ c : Cycle (fixedComplex PC) 0,
        fixedSimplicialIncl SC 0 (mkHomology _ 0 ⟨av, trivial⟩) = mkHomology _ 0 c ∧
        c.1.1 = imC :=
      ⟨_, rfl, rfl⟩
    rw [hc1]
    refine (mk_eq_iff _ _ _ _).mpr ⟨bC, Subtype.ext ?_⟩
    apply tS_inj
    show tS SC 0 ((PC.d 0).toFun bC.1) = tS SC 0 (c.1.1 + -(0 : (PC.obj 0).Carrier))
    rw [bC_d, hc2]
    show _ = tS SC 0 (imC + -(0 : (PC.obj 0).Carrier))
    rw [tS_add, tS_neg, tS_zero]
    have := @toF_map _ (FC.dec 0) _ (SC.dec 0) fvalC av
    refine Eq.trans ?_ (congrArg (· + -0) this.symm)
    show _ = Finsupp.mapDomain fvalC (tS FC 0 av) + -0
    simp only [av, tS_add, tS_neg, tS_gS, Finsupp.mapDomain_add, mapDomain_neg',
      Finsupp.mapDomain_single]
    ext i
    fin_cases i <;> simp [Finsupp.single_apply, qC, pC, fvalC] <;> norm_num

end P3

end OMA.X163011

theorem OMA.solution : type_of% @OMA.S_mo_163011.main :=
  ⟨fun _ C n => ⟨OMA.X163011.part1a C n, OMA.X163011.part1b C n, OMA.X163011.part1c C n⟩,
    fun _ S hfree n => OMA.X163011.part2 S hfree n,
    OMA.X163011.part3a, OMA.X163011.part3b, OMA.X163011.part3c⟩
