import OMAStatements.S_mo_364509
-- Credit: @SirMacke
-- uses note #3083347
-- uses note #3083435
-- uses note #3335107
-- uses note #3335109
-- uses note #3335110
-- uses note #3335111
namespace OMA.MO364509.V9
open Function OMA.S_mo_364509
def qS {G : Type} {n : ℕ} (hn : 2 ≤ n) : G → Fin n :=
  fun _ => ⟨0,by omega⟩
def jw {G : Type} {n : ℕ} (hn : 2 ≤ n) (x : G → Fin n) : Set G :=
  {g | x g ≠ ⟨0,by omega⟩}
def Qb {G : Type} {n : ℕ} (hn : 2 ≤ n) (x : G → Fin n) : Prop :=
  (jw hn x).Finite
noncomputable def qL {G : Type} {n : ℕ} (hn : 2 ≤ n) (x : G → Fin n) : ℕ :=
  Set.ncard (jw hn x)
def Qe {G : Type} {n : ℕ} (hn : 2 ≤ n)
    (f : (G → Fin n) → (G → Fin n)) : Prop :=
  ∀ x : G → Fin n,Qb hn x →
    Qb hn (f x) ∧ qL hn (f x) = qL hn x
noncomputable def vp {G : Type} {n : ℕ} (x : G → Fin n) (a b : G) : G → Fin n:=by
  classical
  exact Function.update (Function.update x a (x b)) b (x a)
lemma zeroCfg_apply {G : Type} {n : ℕ} (hn : 2 ≤ n) (g : G) :
    qS hn g = ⟨0,by omega⟩:=rfl
lemma shift_zeroCfg {G : Type} [Group G] {n : ℕ} (hn : 2 ≤ n) (g : G) :
    shift g (qS hn) = qS hn:=rfl
lemma qcm {G : Type} {n : ℕ} (hn : 2 ≤ n) :
    jw hn (qS (G:=G) hn) = ∅:=by
  ext g;simp [jw,qS]
lemma hasFiniteLive_zeroCfg {G : Type} {n : ℕ} (hn : 2 ≤ n) :
    Qb hn (qS (G:=G) hn):=by
  simp [Qb,qcm]
lemma liveCount_zeroCfg {G : Type} {n : ℕ} (hn : 2 ≤ n) :
    qL hn (qS (G:=G) hn) = 0:=by
  simp [qL,qcm]
lemma qcU {G : Type} [Group G] {n : ℕ} (hn : 2 ≤ n) (g : G) (x : G → Fin n) :
    jw hn (shift g x) = (fun h => g * h) '' jw hn x:=by
  ext h
  simp only [jw,shift,Set.mem_ofPred_eq,Set.mem_image]
  constructor
  · intro hh
    exact ⟨g⁻¹ * h,hh,by group⟩
  · rintro ⟨u,hu,rfl⟩
    simpa [mul_assoc] using hu
lemma qbB {G : Type} [Group G] {n : ℕ} (hn : 2 ≤ n) (g : G)
    {x : G → Fin n} (hx : Qb hn x) : Qb hn (shift g x):=by
  rw [Qb,qcU]
  exact hx.image _
lemma qdJ {G : Type} [Group G] {n : ℕ} (hn : 2 ≤ n) (g : G) (x : G → Fin n) :
    qL hn (shift g x) = qL hn x:=by
  rw [qL,qcU,Set.ncard_image_of_injective _ (mul_right_injective g)]
  rfl
lemma qax {G : Type} {n : ℕ} (hn : 2 ≤ n) :
    Qe hn (id : (G → Fin n) → (G → Fin n)) :=
  fun _ hx => ⟨hx,rfl⟩
lemma ju {G : Type} {n : ℕ} (hn : 2 ≤ n)
    {f g : (G → Fin n) → (G → Fin n)}
    (hf : Qe hn f) (hg : Qe hn g) :
    Qe hn (f ∘ g):=by
  intro x hx
  obtain ⟨h1,h2⟩:=hg x hx
  obtain ⟨h3,h4⟩:=hf (g x) h1
  exact ⟨h3,h4.trans h2⟩
lemma jW {G : Type} {n : ℕ} (hn : 2 ≤ n)
    {f : (G → Fin n) → (G → Fin n)} (hf : Qe hn f) (k : ℕ) :
    Qe hn (f^[k]):=by
  induction k with
  | zero => exact qax hn
  | succ k ih =>
    rw [Function.iterate_succ]
    exact ju hn ih hf
lemma jA {G : Type} {n : ℕ} (x : G → Fin n) (a b : G) :
    vp x a b a = x b:=by
  classical
  simp only [vp]
  by_cases h : a = b
  · subst h;simp
  · rw [Function.update_of_ne h,Function.update_self]
lemma jy {G : Type} {n : ℕ} (x : G → Fin n) (a b : G) :
    vp x a b b = x a:=by
  classical
  simp [vp]
lemma jz {G : Type} {n : ℕ} (x : G → Fin n) {a b g : G}
    (ha : g ≠ a) (hb : g ≠ b) :
    vp x a b g = x g:=by
  classical
  simp [vp,Function.update_of_ne hb,Function.update_of_ne ha]
lemma swapCfg_self {G : Type} {n : ℕ} (x : G → Fin n) (a : G) :
    vp x a a = x:=by
  funext g
  by_cases h : g = a
  · subst h;exact jA x g g
  · exact jz x h h
lemma swapCfg_comm {G : Type} {n : ℕ} (x : G → Fin n) (a b : G) :
    vp x a b = vp x b a:=by
  funext g
  by_cases ha : g = a
  · subst ha;rw [jA,jy]
  · by_cases hb : g = b
    · subst hb;rw [jy,jA]
    · rw [jz x ha hb,jz x hb ha]
lemma qbL {G : Type} {n : ℕ} (x : G → Fin n) (a b : G) :
    vp (vp x a b) a b = x:=by
  funext g
  by_cases ha : g = a
  · subst ha;rw [jA,jy]
  · by_cases hb : g = b
    · subst hb;rw [jy,jA]
    · rw [jz _ ha hb,jz x ha hb]
lemma qc7 {G : Type} [DecidableEq G] {n : ℕ} (x : G → Fin n) (a b : G) :
    vp x a b = Function.update (Function.update x a (x b)) b (x a):=by
  funext g
  by_cases hb : g = b
  · subst hb;simp [jy]
  · by_cases ha : g = a
    · subst ha;simp [jA,Function.update_of_ne hb]
    · simp [jz x ha hb,Function.update_of_ne hb,Function.update_of_ne ha]
lemma qd3 {G : Type} [Group G] {n : ℕ} (g : G) (x : G → Fin n) (a b : G) :
    shift g (vp x a b) = vp (shift g x) (g * a) (g * b):=by
  funext h
  by_cases ha : g⁻¹ * h = a
  · have hga : h = g * a:=by rw [← ha];group
    rw [hga,shift,show g⁻¹ * (g * a) = a by group,jA,jA]
    simp [shift]
  · by_cases hb : g⁻¹ * h = b
    · have hgb : h = g * b:=by rw [← hb];group
      rw [hgb,shift,show g⁻¹ * (g * b) = b by group,jy,jy]
      simp [shift]
    · have hga : h ≠ g * a:=fun heq => ha (by rw [heq];group)
      have hgb : h ≠ g * b:=fun heq => hb (by rw [heq];group)
      rw [shift,jz x ha hb,jz _ hga hgb,shift]
lemma hasFiniteLive_swapCfg {G : Type} {n : ℕ} (hn : 2 ≤ n) (x : G → Fin n) (a b : G)
    (hx : Qb hn x) : Qb hn (vp x a b):=by
  refine (hx.union (Set.toFinite ({a,b} : Set G))).subset ?_
  intro g hg
  by_cases ha : g = a
  · exact Or.inr (by simp [ha])
  · by_cases hb : g = b
    · exact Or.inr (by simp [hb])
    · left
      show x g ≠ ⟨0,by omega⟩
      have hne : vp x a b g ≠ ⟨0,by omega⟩:=hg
      rwa [jz x ha hb] at hne
lemma liveCount_swapCfg {G : Type} {n : ℕ} (hn : 2 ≤ n) (x : G → Fin n) (a b : G) :
    qL hn (vp x a b) = qL hn x:=by
  classical
  have hbij : jw hn (vp x a b) = Equiv.swap a b '' jw hn x:=by
    ext g
    simp only [jw,Set.mem_ofPred_eq,Set.mem_image]
    constructor
    · intro hg
      refine ⟨Equiv.swap a b g,?_,Equiv.swap_apply_self a b g⟩
      by_cases ha : g = a
      · subst ha;simpa [jA] using hg
      · by_cases hb : g = b
        · subst hb;simpa [jy] using hg
        · simpa [Equiv.swap_apply_of_ne_of_ne ha hb,jz x ha hb] using hg
    · rintro ⟨u,hu,rfl⟩
      by_cases ha : u = a
      · subst ha;simpa [jy] using hu
      · by_cases hb : u = b
        · subst hb;simpa [jA] using hu
        · simpa [Equiv.swap_apply_of_ne_of_ne ha hb,jz x ha hb] using hu
  rw [qL,hbij,Set.ncard_image_of_injective _ (Equiv.swap a b).injective]
  rfl
structure Qa (G : Type) [Group G] where
  S : Finset G
  one_not_mem_S : (1 : G) ∉ S
  inv_mem_S : ∀ {s : G},s ∈ S → s⁻¹ ∈ S
  closure_S : Subgroup.closure (S : Set G) = ⊤
  qH : G → G → ℕ
  vf : ∀ u : G,qH u u = 0
  distS_eq_zero : ∀ u v : G,qH u v = 0 ↔ u = v
  qK : ∀ u v : G,qH u v = qH v u
  qJ : ∀ u v w : G,qH u w ≤ qH u v + qH v w
  vm : ∀ g u v : G,qH (g * u) (g * v) = qH u v
  distS_eq_one : ∀ u v : G,qH u v = 1 ↔ u⁻¹ * v ∈ S
  qeA : ∀ u v : G,∀ k : ℕ,qH u v = k + 1 →
    ∃ w : G,qH u w = k ∧ qH w v = 1
  qD : G → ℕ → Finset G
  qO : ∀ u v : G,∀ t : ℕ,v ∈ qD u t ↔ qH u v ≤ t
  qbo : ∀ u : G,∀ t : ℕ,(qD u t).card = (qD 1 t).card
  qdA : ∀ c K m₀ : ℕ,∃ m : ℕ,
    m₀ ≤ m ∧ K * (1 + Nat.log 2 ((qD 1 (c * m)).card)) < (qD 1 m).card
  z : ℤ → G
  qdN : z 0 = 1
  qcf : ∀ i j : ℤ,qH (z i) (z j) = (i - j).natAbs
  vL : G → ℤ
  v9 : ∀ u v : G,(vL u - vL v).natAbs ≤ qH u v
  qcW : ∀ j : ℤ,vL (z j) = j
  qaf : G → ℕ → G
  qek : ∀ v : G,qaf v 0 = v
  qds : ∀ v : G,∀ k : ℕ,qH (qaf v k) (qaf v (k + 1)) = 1
  qbx : ∀ v : G,∀ k : ℕ,vL (qaf v k) = vL v + k
  qee : ∀ v : G,∃ k₀ : ℕ,∃ j₀ : ℤ,∀ k : ℕ,k₀ ≤ k →
    qaf v k = z (j₀ + (k - k₀ : ℕ))
  vG : G → ℤ
  qaa : ∀ u v : G,(vG u - vG v).natAbs ≤ qH u v
  qcX : ∀ j : ℤ,vG (z (-j)) = j
  qac : G → ℕ → G
  qdt : ∀ v : G,qac v 0 = v
  qdu : ∀ v : G,∀ k : ℕ,qH (qac v k) (qac v (k + 1)) = 1
  qaW : ∀ v : G,∀ k : ℕ,vG (qac v k) = vG v + k
  qdc : ∀ v : G,∃ k₀ : ℕ,∃ j₀ : ℤ,∀ k : ℕ,k₀ ≤ k →
    qac v k = z (-(j₀ + (k - k₀ : ℕ)))
def Qa.b {G : Type} [Group G] (ctx : Qa G) (t : ℕ) : ℕ :=
  (ctx.qD 1 t).card
lemma Qa.card_ballS_eq_b {G : Type} [Group G] (ctx : Qa G)
    (u : G) (t : ℕ) : (ctx.qD u t).card = ctx.b t :=
  ctx.qbo u t
lemma Qa.vr {G : Type} [Group G] (ctx : Qa G)
    (u : G) (t : ℕ) : u ∈ ctx.qD u t:=by
  rw [ctx.qO,ctx.vf]
  exact Nat.zero_le t
lemma Qa.qeH {G : Type} [Group G] (ctx : Qa G) (t : ℕ) :
    0 < ctx.b t :=
  Finset.card_pos.2 ⟨1,ctx.vr 1 t⟩
lemma Qa.jl {G : Type} [Group G] (ctx : Qa G)
    (u : G) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) : ctx.qD u t₁ ⊆ ctx.qD u t₂:=by
  intro v hv
  rw [ctx.qO] at hv ⊢
  exact le_trans hv ht
lemma Qa.qeD {G : Type} [Group G] (ctx : Qa G)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) : ctx.b t₁ ≤ ctx.b t₂ :=
  Finset.card_le_card (ctx.jl 1 ht)
lemma Qa.qd6 {G : Type} [Group G] (ctx : Qa G) (t : ℕ) :
    t + 1 ≤ ctx.b t:=by
  classical
  have hinj : Function.Injective (fun i : Fin (t + 1) => ctx.z i.val):=by
    intro i j hij
    dsimp only at hij
    have h:=ctx.qcf i.val j.val
    rw [hij,ctx.vf] at h
    exact Fin.ext (by omega)
  have hsub : (Finset.univ.image fun i : Fin (t + 1) => ctx.z i.val) ⊆ ctx.qD 1 t:=by
    intro g hg
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.1 hg
    rw [ctx.qO,← ctx.qdN,ctx.qcf]
    omega
  calc
    t + 1 = (Finset.univ : Finset (Fin (t + 1))).card:=by simp
    _ = (Finset.univ.image fun i : Fin (t + 1) => ctx.z i.val).card :=
      (Finset.card_image_of_injective _ hinj).symm
    _ ≤ ctx.b t:=Finset.card_le_card hsub
lemma Qa.vj {G : Type} [Group G] (ctx : Qa G)
    (u δ : G) : ctx.qH u (u * δ) = ctx.qH 1 δ:=by
  have h:=ctx.vm u 1 δ
  simpa using h
lemma Qa.jT {G : Type} [Group G] (ctx : Qa G)
    (u v : G) : ctx.qH 1 (u⁻¹ * v) = ctx.qH u v:=by
  have h:=ctx.vm u 1 (u⁻¹ * v)
  simpa [mul_assoc] using h.symm
lemma Qa.qd5 {G : Type} [Group G] (ctx : Qa G)
    (δ : G) : ctx.qH 1 δ⁻¹ = ctx.qH 1 δ:=by
  calc
    ctx.qH 1 δ⁻¹ = ctx.qH δ 1:=by simpa using (ctx.vm δ 1 δ⁻¹).symm
    _ = ctx.qH 1 δ:=ctx.qK δ 1
lemma Qa.jZ {G : Type} [Group G] (ctx : Qa G)
    (g u v : G) (t : ℕ) : g * v ∈ ctx.qD (g * u) t ↔ v ∈ ctx.qD u t:=by
  simp only [ctx.qO,ctx.vm]
lemma Qa.qa5 {G : Type} [Group G] (ctx : Qa G)
    (u v : G) (t : ℕ) : v ∈ ctx.qD u t ↔ u ∈ ctx.qD v t:=by
  simp only [ctx.qO,ctx.qK]
lemma Qa.qdL {G : Type} [Group G] (ctx : Qa G)
    (v : G) (i j : ℕ) : ctx.qH (ctx.qaf v i) (ctx.qaf v j) ≤ (i - j : ℤ).natAbs:=by
  wlog hij : i ≤ j generalizing i j
  · rw [ctx.qK,show (i - j : ℤ).natAbs = (j - i : ℤ).natAbs by omega]
    exact this j i (le_of_not_ge hij)
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hij
  have : ((i : ℤ) - ((i + d : ℕ) : ℤ)).natAbs = d:=by omega
  rw [this]
  clear hij this
  induction d with
  | zero => simp [ctx.vf]
  | succ d ih =>
    calc
      ctx.qH (ctx.qaf v i) (ctx.qaf v (i + (d + 1)))
          ≤ ctx.qH (ctx.qaf v i) (ctx.qaf v (i + d)) +
              ctx.qH (ctx.qaf v (i + d)) (ctx.qaf v (i + d + 1)) :=
            by simpa [Nat.add_assoc] using
              ctx.qJ (ctx.qaf v i) (ctx.qaf v (i + d))
                (ctx.qaf v (i + d + 1))
      _ ≤ d + 1:=Nat.add_le_add ih (le_of_eq (ctx.qds v (i + d)))
lemma Qa.distS_rayPos {G : Type} [Group G] (ctx : Qa G)
    (v : G) (i j : ℕ) : ctx.qH (ctx.qaf v i) (ctx.qaf v j) = (i - j : ℤ).natAbs:=by
  apply le_antisymm (ctx.qdL v i j)
  have h:=ctx.v9 (ctx.qaf v i) (ctx.qaf v j)
  rw [ctx.qbx,ctx.qbx] at h
  have heq : (ctx.vL v + (i : ℤ) - (ctx.vL v + (j : ℤ))).natAbs =
      (i - j : ℤ).natAbs:=by congr 1;omega
  rwa [heq] at h
lemma Qa.qcp {G : Type} [Group G] (ctx : Qa G)
    (v : G) (i j : ℕ) : ctx.qH (ctx.qac v i) (ctx.qac v j) ≤ (i - j : ℤ).natAbs:=by
  wlog hij : i ≤ j generalizing i j
  · rw [ctx.qK,show (i - j : ℤ).natAbs = (j - i : ℤ).natAbs by omega]
    exact this j i (le_of_not_ge hij)
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hij
  have : ((i : ℤ) - ((i + d : ℕ) : ℤ)).natAbs = d:=by omega
  rw [this]
  clear hij this
  induction d with
  | zero => simp [ctx.vf]
  | succ d ih =>
    calc
      ctx.qH (ctx.qac v i) (ctx.qac v (i + (d + 1)))
          ≤ ctx.qH (ctx.qac v i) (ctx.qac v (i + d)) +
              ctx.qH (ctx.qac v (i + d)) (ctx.qac v (i + d + 1)) :=
            by simpa [Nat.add_assoc] using
              ctx.qJ (ctx.qac v i) (ctx.qac v (i + d))
                (ctx.qac v (i + d + 1))
      _ ≤ d + 1:=Nat.add_le_add ih (le_of_eq (ctx.qdu v (i + d)))
lemma Qa.distS_rayNeg {G : Type} [Group G] (ctx : Qa G)
    (v : G) (i j : ℕ) : ctx.qH (ctx.qac v i) (ctx.qac v j) = (i - j : ℤ).natAbs:=by
  apply le_antisymm (ctx.qcp v i j)
  have h:=ctx.qaa (ctx.qac v i) (ctx.qac v j)
  rw [ctx.qaW,ctx.qaW] at h
  have heq : (ctx.vG v + (i : ℤ) - (ctx.vG v + (j : ℤ))).natAbs =
      (i - j : ℤ).natAbs:=by congr 1;omega
  rwa [heq] at h
lemma Qa.qc5 {G : Type} [Group G] (ctx : Qa G)
    (u v : G) : ctx.vL u - ctx.vL v ≤ ctx.qH u v:=by
  have h:=ctx.v9 u v
  omega
lemma Qa.busemannNeg_sub_le {G : Type} [Group G] (ctx : Qa G)
    (u v : G) : ctx.vG u - ctx.vG v ≤ ctx.qH u v:=by
  have h:=ctx.qaa u v
  omega
lemma Qa.qcP {G : Type} [Group G] (ctx : Qa G)
    (v : G) : ctx.vL v + ctx.vG v ≤ 0:=by
  obtain ⟨k₀,j₀,hmerge⟩:=ctx.qdc v
  have hpt : ctx.qac v k₀ = ctx.z (-j₀):=by simpa using hmerge k₀ le_rfl
  have hneg : ctx.vG v + (k₀ : ℤ) = j₀:=by
    have:=ctx.qaW v k₀
    rw [hpt,ctx.qcX] at this
    omega
  have hdist : ctx.qH v (ctx.z (-j₀)) ≤ k₀:=by
    have:=ctx.qcp v 0 k₀
    rw [ctx.qdt,hpt] at this
    simpa using this
  have hpos:=ctx.qc5 v (ctx.z (-j₀))
  rw [ctx.qcW] at hpos
  omega
def Qh {G : Type} [Group G] {n : ℕ} (ctx : Qa G)
    (f : (G → Fin n) → (G → Fin n)) (rad : ℕ) : Prop :=
  ∀ x y : G → Fin n,∀ g : G,(∀ h ∈ ctx.qD g rad,x h = y h) → f x g = f y g
lemma qb6 {G : Type} [Group G] {n : ℕ} {ctx : Qa G}
    {f : (G → Fin n) → (G → Fin n)} {r₁ r₂ : ℕ} (hf : Qh ctx f r₁) (hr : r₁ ≤ r₂) :
    Qh ctx f r₂ :=
  fun x y g hxy => hf x y g (fun h hh => hxy h (ctx.jl g hr hh))
lemma qdT {G : Type} [Group G] {n : ℕ} (ctx : Qa G) :
    Qh ctx (id : (G → Fin n) → (G → Fin n)) 0 :=
  fun _ _ g hxy => hxy g (ctx.vr g 0)
lemma vb {G : Type} [Group G] {n : ℕ} {ctx : Qa G}
    {f g : (G → Fin n) → (G → Fin n)} {rf rg : ℕ}
    (hf : Qh ctx f rf) (hg : Qh ctx g rg) :
    Qh ctx (f ∘ g) (rf + rg):=by
  intro x y u hxy
  apply hf (g x) (g y) u
  intro v hv
  apply hg x y v
  intro w hw
  apply hxy w
  rw [ctx.qO] at hv hw ⊢
  exact le_trans (ctx.qJ u v w) (Nat.add_le_add hv hw)
lemma vX {G : Type} [Group G] {n : ℕ} {ctx : Qa G}
    {f : (G → Fin n) → (G → Fin n)} {rf : ℕ} (hf : Qh ctx f rf) (k : ℕ) :
    Qh ctx (f^[k]) (k * rf):=by
  induction k with
  | zero => simpa using qdT (n:=n) ctx
  | succ k ih =>
    rw [Function.iterate_succ,show (k + 1) * rf = k * rf + rf by ring]
    exact vb ih hf
lemma qaP {G : Type} [Group G] {n : ℕ} {ctx : Qa G}
    {f : (G → Fin n) → (G → Fin n)} {rad : ℕ} (hf : Qh ctx f rad) :
    Continuous f:=by
  refine continuous_pi fun g => ?_
  rw [continuous_iff_continuousAt]
  intro x
  have hopen : IsOpen {y : G → Fin n | ∀ h ∈ ctx.qD g rad,y h = x h}:=by
    have : {y : G → Fin n | ∀ h ∈ ctx.qD g rad,y h = x h} =
        ⋂ h ∈ ctx.qD g rad,(fun y : G → Fin n => y h) ⁻¹' {x h}:=by
      ext y;simp
    rw [this]
    exact isOpen_biInter_finset fun h _ => (isOpen_discrete _).preimage (continuous_apply h)
  have hmem : x ∈ {y : G → Fin n | ∀ h ∈ ctx.qD g rad,y h = x h}:=fun _ _ => rfl
  rw [continuousAt_def]
  intro U hU
  exact Filter.mem_of_superset (hopen.mem_nhds hmem) fun y hy => by
    change f y g ∈ U
    rw [hf y x g hy]
    exact mem_of_mem_nhds hU
lemma qcM {α : Type*} {m : ℕ} (s : Finset α) (forb : α → Fin m)
    (hcard : s.card < m) : ∃ k : Fin m,∀ a ∈ s,k ≠ forb a:=by
  classical
  have hlt : (s.image forb).card < (Finset.univ : Finset (Fin m)).card:=by
    calc
      (s.image forb).card ≤ s.card:=Finset.card_image_le
      _ < m:=hcard
      _ = (Finset.univ : Finset (Fin m)).card:=by simp
  obtain ⟨k,_,hk⟩:=Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨k,fun a ha heq => hk (heq ▸ Finset.mem_image_of_mem forb ha)⟩
lemma qa7 {G : Type} [Group G] (ctx : Qa G) (J : ℕ)
    (others : Finset G) (u : G) (hsub : others ⊆ ctx.qD u J)
    (forb : G → Fin (ctx.b (2 * J) + 1)) :
    ∃ k : Fin (ctx.b (2 * J) + 1),∀ w ∈ others,k ≠ forb w:=by
  apply qcM others forb
  calc
    others.card ≤ (ctx.qD u J).card:=Finset.card_le_card hsub
    _ = ctx.b J:=ctx.qbo u J
    _ ≤ ctx.b (2 * J):=ctx.qeD (by omega)
    _ < ctx.b (2 * J) + 1:=Nat.lt_succ_self _
structure QI {G : Type} [Group G] (ctx : Qa G) (n : ℕ) (hn : 2 ≤ n) where
  qcu :
    (∀ g : G,IsOfFinOrder g) →
    ∀ (F Qt : (G → Fin n) → (G → Fin n)) (a : ℕ),
      (∀ x,Qt (F x) = x) →
      (∀ x,F (Qt x) = x) →
      (∀ g x,F (shift g x) = shift g (F x)) →
      (∀ g x,Qt (shift g x) = shift g (Qt x)) →
      F (qS hn) = qS hn →
      Qt (qS hn) = qS hn →
      Qh ctx F a →
      Qh ctx Qt a →
      Qe hn F →
      Qe hn Qt →
      ∃ dispBound : ℕ → ℕ,
        ∀ (x : G → Fin n),Qb hn x →
          ∃ P : ℕ,0 < P ∧
            F^[P] x = x ∧
            ∀ t : ℕ,∀ g : G,(F^[t] x) g ≠ ⟨0,by omega⟩ →
              ∃ q : G,x q ≠ ⟨0,by omega⟩ ∧ ctx.qH g q ≤ dispBound (qL hn x)
lemma qay {α : Type*} {F Qt : α → α} {P : ℕ} {x : α}
    (hleft : ∀ y,Qt (F y) = y) (hP : 0 < P) (hper : F^[P] x = x) (t : ℕ) :
    ∃ r : ℕ,Qt^[t] x = F^[r] x:=by
  have hcancel : ∀ k y,Qt^[k] (F^[k] y) = y:=by
    intro k
    induction k with
    | zero => intro y;rfl
    | succ k ih =>
      intro y
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply,ih,hleft]
  have hmul : ∀ m,F^[m * P] x = x:=by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show (m + 1) * P = m * P + P by ring,Function.iterate_add_apply,hper,ih]
  refine ⟨t * P - t,?_⟩
  have hle : t ≤ t * P:=Nat.le_mul_of_pos_right t hP
  calc
    Qt^[t] x = Qt^[t] (F^[t * P] x):=by rw [hmul t]
    _ = Qt^[t] (F^[t + (t * P - t)] x):=by rw [Nat.add_sub_of_le hle]
    _ = Qt^[t] (F^[t] (F^[t * P - t] x)):=by rw [Function.iterate_add_apply]
    _ = F^[t * P - t] x:=hcancel t _
inductive Track where
  | upper
  | lower
  deriving DecidableEq,Repr
structure Qz (G : Type) (keyMod : ℕ) where
  key : Fin keyMod
  guess : Fin keyMod
  instr : Option G
  deriving DecidableEq
structure Qp (G : Type) (keyMod n : ℕ) (hn : 2 ≤ n) (C : ℕ) where
  exch : Fin C → Qz G keyMod
  cargo : Fin C → Fin n
  jk : Option G
  v7 : Fin keyMod
  vy : Fin keyMod
  jx : Bool
structure QB (G : Type) (keyMod n : ℕ) (hn : 2 ≤ n) where
  isHead : Bool
  qbj : Qz G keyMod
  qcG : Qz G keyMod
  qca : Fin n
  qcd : Fin n
structure Qd (G : Type) (keyMod n : ℕ) (hn : 2 ≤ n) (C : ℕ) where
  isHead : Bool
  jM : Option G
  jH : Option G
  upper : Qp G keyMod n hn C
  lower : Qp G keyMod n hn C
def qas (G : Type) (keyMod : ℕ) [NeZero keyMod] : Qz G keyMod :=
  { key:=0,guess:=0,instr:=none }
def jB (G : Type) (keyMod n : ℕ) (hn : 2 ≤ n) (C : ℕ) [NeZero keyMod] :
    Qp G keyMod n hn C :=
  { exch:=fun _ => qas G keyMod
    cargo:=fun _ => ⟨0,by omega⟩
    jk:=none
    v7:=0
    vy:=0
    jx:=false }
def vU (G : Type) (keyMod n : ℕ) (hn : 2 ≤ n) (C : ℕ) [NeZero keyMod]
    (pred : Option G) : Qd G keyMod n hn C :=
  { isHead:=true
    jM:=pred
    jH:=none
    upper:=jB G keyMod n hn C
    lower:=jB G keyMod n hn C }
def Qp.getCargo {G : Type} {keyMod n : ℕ} {hn : 2 ≤ n} {C : ℕ}
    (rec : Qp G keyMod n hn C) (c : Fin C) : Fin n:=rec.cargo c
def Qp.vP {G : Type} {keyMod n : ℕ} {hn : 2 ≤ n} {C : ℕ}
    (rec : Qp G keyMod n hn C) (c : Fin C) (a : Fin n) :
    Qp G keyMod n hn C :=
  { rec with cargo:=Function.update rec.cargo c a }
def QB.vP {G : Type} {keyMod n : ℕ} {hn : 2 ≤ n}
    (sd : QB G keyMod n hn) (tr : Track) (a : Fin n) :
    QB G keyMod n hn :=
  match tr with
  | .upper => { sd with qca:=a }
  | .lower => { sd with qcd:=a }
def Qd.vP {G : Type} {keyMod n : ℕ} {hn : 2 ≤ n} {C : ℕ}
    (bd : Qd G keyMod n hn C) (tr : Track) (c : Fin C) (a : Fin n) :
    Qd G keyMod n hn C :=
  match tr with
  | .upper => { bd with upper:=bd.upper.vP c a }
  | .lower => { bd with lower:=bd.lower.vP c a }
def Qd.jR {G : Type} {keyMod n : ℕ} {hn : 2 ≤ n} {C : ℕ}
    (bd : Qd G keyMod n hn C) (fwd : G) : Qd G keyMod n hn C :=
  { bd with
    isHead:=false
    jH:=some fwd
    upper:={ bd.upper with jx:=false } }
def Qd.jI {G : Type} {keyMod n : ℕ} {hn : 2 ≤ n} {C : ℕ}
    (bd : Qd G keyMod n hn C) : Qd G keyMod n hn C :=
  { bd with
    isHead:=true
    jH:=none
    upper:={ bd.upper with jx:=true } }
def Qd.qaE {G : Type} {keyMod n : ℕ} {hn : 2 ≤ n} {C : ℕ}
    (bd : Qd G keyMod n hn C)
    (up lo : Qp G keyMod n hn C) : Qd G keyMod n hn C :=
  { bd with upper:=up,lower:=lo }
def Qi {G : Type} [Group G] (ctx : Qa G)
    (lo hi : ℕ) (o : Option G) : Prop :=
  ∀ δ : G,o = some δ → lo ≤ ctx.qH 1 δ ∧ ctx.qH 1 δ ≤ hi
def Qd.Valid {G : Type} [Group G] {keyMod n : ℕ} {hn : 2 ≤ n} {C : ℕ}
    (ctx : Qa G) (D L : ℕ) (bd : Qd G keyMod n hn C) : Prop :=
  Qi ctx (D / 2) D bd.jM ∧
  Qi ctx (D / 2) D bd.jH ∧
  Qi ctx (D / 2) D bd.upper.jk ∧
  Qi ctx (D / 2) D bd.lower.jk ∧
  (∀ c : Fin C,Qi ctx 0 L (bd.upper.exch c).instr) ∧
  (∀ c : Fin C,Qi ctx 0 L (bd.lower.exch c).instr)
lemma jY {G : Type} [Group G] (ctx : Qa G) (lo hi : ℕ) :
    Qi ctx lo hi none:=by
  intro δ h;cases h
lemma vu {G : Type} [Group G] (ctx : Qa G) (lo hi : ℕ) (δ : G)
    (hlo : lo ≤ ctx.qH 1 δ) (hhi : ctx.qH 1 δ ≤ hi) :
    Qi ctx lo hi (some δ):=by
  intro δ' h;cases h;exact ⟨hlo,hhi⟩
lemma qcq {G : Type} [Group G] (ctx : Qa G)
    {keyMod n : ℕ} {hn : 2 ≤ n} {C : ℕ} [NeZero keyMod] (D L : ℕ)
    {pred : Option G} (hpred : Qi ctx (D / 2) D pred) :
    (vU G keyMod n hn C pred).Valid ctx D L :=
  ⟨hpred,jY ctx _ _,jY ctx _ _,jY ctx _ _,
    fun _ => jY ctx _ _,fun _ => jY ctx _ _⟩
lemma Qd.Valid.jR {G : Type} [Group G] {ctx : Qa G}
    {keyMod n : ℕ} {hn : 2 ≤ n} {C : ℕ} {D L : ℕ}
    {bd : Qd G keyMod n hn C} (hbd : bd.Valid ctx D L)
    {fwd : G} (hfwd : D / 2 ≤ ctx.qH 1 fwd ∧ ctx.qH 1 fwd ≤ D) :
    (bd.jR fwd).Valid ctx D L :=
  ⟨hbd.1,vu ctx _ _ fwd hfwd.1 hfwd.2,
    hbd.2.2.1,hbd.2.2.2.1,hbd.2.2.2.2.1,hbd.2.2.2.2.2⟩
lemma Qd.Valid.jI {G : Type} [Group G] {ctx : Qa G}
    {keyMod n : ℕ} {hn : 2 ≤ n} {C : ℕ} {D L : ℕ}
    {bd : Qd G keyMod n hn C} (hbd : bd.Valid ctx D L) :
    bd.jI.Valid ctx D L :=
  ⟨hbd.1,jY ctx _ _,
    hbd.2.2.1,hbd.2.2.2.1,hbd.2.2.2.2.1,hbd.2.2.2.2.2⟩
structure Qn {G : Type} [Group G] (ctx : Qa G) (n : ℕ) (hn : 2 ≤ n) where
  b : ℕ
  C : ℕ
  r : ℕ
  R : ℕ
  D : ℕ
  L : ℕ
  J : ℕ
  M : ℕ
  W : ℕ
  K : ℕ
  hR : R = 100 * (C + 1) * r
  hD : D = 10 ^ 6 * R
  hL : L = 100 * D
  hJ : J = 100 * L
  hW : W = 10 ^ 6
  hK : K = 1000
  hC : 1 ≤ C
  hM : 1 ≤ M
  hb : 12 < b
  qex : 3 * b < r / 2
  qe6 : 10 * 2 ^ (2 * C + 2) + 3 ≤ r
  jE : (G → Fin n) → G → Prop
  qY : (G → Fin n) → G → Fin C → Prop
  qA : (G → Fin n) → G → Prop
  jp : G → Track → G
  jv : (G → Fin n) → G → Fin C → QB G (ctx.b (2 * J) + 1) n hn
  qB : (G → Fin n) → G → Qd G (ctx.b (2 * J) + 1) n hn C
  qT : (G → Fin n) → G → Qd G (ctx.b (2 * J) + 1) n hn C → (G → Fin n)
  qX : (G → Fin n) → G → G → (G → Fin n)
  jG : (G → Fin n) → G → (G → Fin n)
  qaO : ∀ x y : G → Fin n,∀ v : G,
    (∀ g ∈ ctx.qD v r,x g = y g) → (jE x v ↔ jE y v)
  qby : ∀ x y : G → Fin n,∀ u : G,∀ c : Fin C,
    (∀ g ∈ ctx.qD u (3 * r),x g = y g) → (qY x u c ↔ qY y u c)
  qam : ∀ x y : G → Fin n,∀ u : G,∀ c : Fin C,
    (∀ g ∈ ctx.qD u r,x g = y g) → jv x u c = jv y u c
  jJ : ∀ x y : G → Fin n,∀ v : G,
    (∀ g ∈ ctx.qD v (20 * R),x g = y g) → (qA x v ↔ qA y v)
  jL : ∀ x y : G → Fin n,∀ v : G,
    (∀ g ∈ ctx.qD v R,x g = y g) → qB x v = qB y v
  qeg : ∀ g : G,∀ x : G → Fin n,∀ v : G,
    jE (shift g x) (g * v) ↔ jE x v
  qco : ∀ g : G,∀ x : G → Fin n,∀ u : G,∀ c : Fin C,
    qY (shift g x) (g * u) c ↔ qY x u c
  vA : ∀ g : G,∀ x : G → Fin n,∀ v : G,
    qA (shift g x) (g * v) ↔ qA x v
  qbz : ∀ g u : G,∀ tr : Track,jp (g * u) tr = g * jp u tr
  qbC : ∀ g : G,∀ x : G → Fin n,∀ u : G,∀ c : Fin C,
    jv (shift g x) (g * u) c = jv x u c
  vB : ∀ g : G,∀ x : G → Fin n,∀ v : G,
    qB (shift g x) (g * v) = qB x v
  qbi : ∀ g : G,∀ x : G → Fin n,∀ v : G,
    ∀ bd : Qd G (ctx.b (2 * J) + 1) n hn C,
      qT (shift g x) (g * v) bd = shift g (qT x v bd)
  qbf : ∀ g : G,∀ x : G → Fin n,∀ w pred : G,
    qX (shift g x) (g * w) pred = shift g (qX x w pred)
  qbh : ∀ g : G,∀ x : G → Fin n,∀ w : G,
    jG (shift g x) (g * w) = shift g (jG x w)
  qch : ∀ v : G,¬ jE (qS hn) v
  qbJ : ∀ u : G,∀ c : Fin C,¬ qY (qS hn) u c
  jS : ∀ x : G → Fin n,∀ v : G,qA x v → jE x v
  qaS : ∀ x : G → Fin n,∀ v : G,∀ c : Fin C,
    qA x v → qY x (v * ctx.z (10 * (c.val + 1) * r)) c
  qag : ∀ x : G → Fin n,∀ v u : G,∀ c : Fin C,
    qA x v → qY x u c → u ∈ ctx.qD v (R + r) →
    u = v * ctx.z (10 * (c.val + 1) * r)
  vN : ∀ x : G → Fin n,∀ v : G,∀ c : Fin C,
    qA x v →
    jv x (v * ctx.z (10 * (c.val + 1) * r)) c =
      { isHead:=(qB x v).isHead
        qbj:=(qB x v).upper.exch c
        qcG:=(qB x v).lower.exch c
        qca:=(qB x v).upper.cargo c
        qcd:=(qB x v).lower.cargo c }
  jn : ∀ x : G → Fin n,∀ v : G,
    qA x v → (qB x v).Valid ctx D L
  qb1 : ∀ x : G → Fin n,∀ v w : G,
    qA x v → qA x w → v ≠ w → 19 * R < ctx.qH v w
  qeh : ∀ x : G → Fin n,∀ u₁ : G,∀ c₁ : Fin C,∀ u₂ : G,∀ c₂ : Fin C,
    qY x u₁ c₁ → qY x u₂ c₂ → (u₁ ≠ u₂ ∨ c₁ ≠ c₂) → 2 * r < ctx.qH u₁ u₂
  vo : ∀ u : G,∀ tr : Track,ctx.qH u (jp u tr) ≤ r / 2
  qdj : ∀ u : G,∀ tr : Track,3 * b < ctx.qH u (jp u tr)
  qcO : ∀ u : G,3 < ctx.qH (jp u .upper) (jp u .lower)
  qcV : ∀ x : G → Fin n,∀ u : G,∀ c : Fin C,
    qY x u c →
      x (jp u .upper) = (jv x u c).qca ∧
      x (jp u .lower) = (jv x u c).qcd
  vD : ∀ x : G → Fin n,∀ v : G,
    qA x v →
    ((ctx.qD v R).filter (fun g =>
      @decide (x g ≠ ⟨0,by omega⟩) (Classical.propDecidable _))).card =
      M +
      (if (qB x v).upper.jx then M else 0) +
      (if (qB x v).lower.jx then M else 0) +
      ((Finset.univ : Finset (Fin C)).filter (fun c =>
        @decide ((qB x v).upper.cargo c ≠ ⟨0,by omega⟩) (Classical.propDecidable _))).card +
      ((Finset.univ : Finset (Fin C)).filter (fun c =>
        @decide ((qB x v).lower.cargo c ≠ ⟨0,by omega⟩) (Classical.propDecidable _))).card
  qbs : ∀ x : G → Fin n,∀ u : G,∀ c : Fin C,∀ tr : Track,∀ a : Fin n,
    qY x u c →
    let y:=@Function.update G (fun _ => Fin n) (Classical.decEq G) x (jp u tr) a
    (∀ w : G,∀ c' : Fin C,qY y w c' ↔ qY x w c') ∧
    (∀ w : G,∀ c' : Fin C,qY x w c' → (w ≠ u ∨ c' ≠ c) →
      jv y w c' = jv x w c') ∧
    jv y u c = (jv x u c).vP tr a
  qa2 : ∀ x : G → Fin n,∀ v : G,∀ c : Fin C,∀ tr : Track,∀ a : Fin n,
    qA x v →
    let y:=@Function.update G (fun _ => Fin n) (Classical.decEq G)
      x (jp (v * ctx.z (10 * (c.val + 1) * r)) tr) a
    (∀ w : G,qA y w ↔ qA x w) ∧
    (∀ w : G,jE y w ↔ jE x w) ∧
    (∀ w : G,qA x w → w ≠ v → qB y w = qB x w) ∧
    qB y v = (qB x v).vP tr c a
  jt : ∀ x : G → Fin n,∀ v : G,
    ∀ bd : Qd G (ctx.b (2 * J) + 1) n hn C,∀ g : G,
      g ∉ ctx.qD v R → qT x v bd g = x g
  jC : ∀ x : G → Fin n,∀ v : G,
    ∀ bd : Qd G (ctx.b (2 * J) + 1) n hn C,
      qA x v → bd.Valid ctx D L → qA (qT x v bd) v
  jD : ∀ x : G → Fin n,∀ v : G,
    ∀ bd : Qd G (ctx.b (2 * J) + 1) n hn C,
      qA x v → bd.Valid ctx D L → qB (qT x v bd) v = bd
  vk : ∀ x : G → Fin n,∀ v : G,
    ∀ bd : Qd G (ctx.b (2 * J) + 1) n hn C,∀ u : G,
      qA x v → bd.Valid ctx D L → u ≠ v →
      (qA (qT x v bd) u ↔ qA x u)
  va : ∀ x : G → Fin n,∀ v : G,
    ∀ bd : Qd G (ctx.b (2 * J) + 1) n hn C,∀ u : G,
      qA x v → bd.Valid ctx D L → qA x u → u ≠ v →
      qB (qT x v bd) u = qB x u
  vh : ∀ x : G → Fin n,∀ v : G,
    ∀ bd : Qd G (ctx.b (2 * J) + 1) n hn C,∀ u : G,
      qA x v → bd.Valid ctx D L →
      (jE (qT x v bd) u ↔ jE x u)
  qaz : ∀ x : G → Fin n,∀ v : G,
    ∀ bd : Qd G (ctx.b (2 * J) + 1) n hn C,∀ u : G,∀ c : Fin C,
      qA x v → bd.Valid ctx D L →
      (qY (qT x v bd) u c ↔ qY x u c) ∧
      (qY x u c → u ≠ v * ctx.z (10 * (c.val + 1) * r) →
        jv (qT x v bd) u c = jv x u c)
  vS : ∀ x y : G → Fin n,∀ v : G,
    qA x v → qA y v →
    qB x v = qB y v →
    ∀ g ∈ ctx.qD v R,x g = y g
  jP : ∀ x : G → Fin n,∀ w pred g : G,
    g ∉ ctx.qD w R → qX x w pred g = x g
  jQ : ∀ x : G → Fin n,∀ w pred : G,
    (∀ g ∈ ctx.qD w (20 * R),x g = ⟨0,by omega⟩) →
    D / 2 ≤ ctx.qH 1 pred → ctx.qH 1 pred ≤ D →
    qA (qX x w pred) w ∧
    qB (qX x w pred) w =
      vU G (ctx.b (2 * J) + 1) n hn C (some pred)
  qaH : ∀ x : G → Fin n,∀ w pred u : G,
    (∀ g ∈ ctx.qD w (20 * R),x g = ⟨0,by omega⟩) →
    D / 2 ≤ ctx.qH 1 pred → ctx.qH 1 pred ≤ D →
    jE (qX x w pred) u → u = w ∨ jE x u
  vM : ∀ x : G → Fin n,∀ w pred u : G,
    (∀ g ∈ ctx.qD w (22 * R),x g = ⟨0,by omega⟩) →
    D / 2 ≤ ctx.qH 1 pred → ctx.qH 1 pred ≤ D →
    u ≠ w → (qA (qX x w pred) u ↔ qA x u)
  vJ : ∀ x : G → Fin n,∀ w pred u : G,
    (∀ g ∈ ctx.qD w (22 * R),x g = ⟨0,by omega⟩) →
    D / 2 ≤ ctx.qH 1 pred → ctx.qH 1 pred ≤ D →
    qA x u → u ≠ w → qB (qX x w pred) u = qB x u
  qbV : ∀ x : G → Fin n,∀ w pred : G,
    (∀ g ∈ ctx.qD w R,x g = ⟨0,by omega⟩) →
    D / 2 ≤ ctx.qH 1 pred → ctx.qH 1 pred ≤ D →
    Qb hn x →
    Qb hn (qX x w pred) ∧
    qL hn (qX x w pred) = qL hn x + M
  jU : ∀ x : G → Fin n,∀ w g : G,
    g ∉ ctx.qD w R → jG x w g = x g
  jX : ∀ x : G → Fin n,∀ w g : G,
    g ∈ ctx.qD w R → jG x w g = ⟨0,by omega⟩
  qbd : ∀ x : G → Fin n,∀ w pred : G,
    (∀ g ∈ ctx.qD w R,x g = ⟨0,by omega⟩) →
    jG (qX x w pred) w = x
  qbc : ∀ x : G → Fin n,∀ w pred : G,
    qA x w →
    qB x w = vU G (ctx.b (2 * J) + 1) n hn C (some pred) →
    qX (jG x w) w pred = x
  qaj : ∀ x : G → Fin n,∀ w u : G,
    qA x w →
    (∀ g ∈ ctx.qD w (22 * R),g ∉ ctx.qD w R → x g = ⟨0,by omega⟩) →
    u ≠ w → (qA (jG x w) u ↔ qA x u)
  qab : ∀ x : G → Fin n,∀ w u : G,
    qA x w →
    (∀ g ∈ ctx.qD w (22 * R),g ∉ ctx.qD w R → x g = ⟨0,by omega⟩) →
    qA x u → u ≠ w → qB (jG x w) u = qB x u
  qaU : ∀ x : G → Fin n,∀ w u : G,
    jE (jG x w) u → jE x u
  qaZ : ∀ x : G → Fin n,∀ k : G,∀ a : Fin n,
    let y:=@Function.update G (fun _ => Fin n) (Classical.decEq G) x k a
    ∃ c : Fin C,
      (∀ u : G,qY y u c ↔ qY x u c) ∧
      (∀ u : G,qY x u c → k ∉ ctx.qD u r)
  vZ : ∀ x y : G → Fin n,∀ v w : G,
    qA x v →
    ((ctx.qD v (10 * R)).filter (fun g =>
      @decide (x g ≠ y g) (Classical.propDecidable _))).card ≤ C →
    w ∈ ctx.qD v (5 * R) → jE y w → w = v
  qbe : ∀ x : G → Fin n,∀ v w : G,
    qA x v → w ∈ ctx.qD v (19 * R) → jE x w → w = v
  v3 : ∀ x y : G → Fin n,∀ u : G,∀ c : Fin C,
    ((ctx.qD u (r / 2)).filter (fun g =>
      @decide (x g ≠ y g) (Classical.propDecidable _))).card ≤ C →
    qY y u c → ∃ q ∈ ctx.qD u (r / 2),x q ≠ ⟨0,by omega⟩
  jO : ∀ x y : G → Fin n,∀ w : G,
    ((ctx.qD w r).filter (fun g =>
      @decide (x g ≠ y g) (Classical.propDecidable _))).card ≤ C →
    jE y w → ∃ q ∈ ctx.qD w r,x q ≠ ⟨0,by omega⟩
section DerivedCode
variable {G : Type} [Group G] {ctx : Qa G} {n : ℕ} {hn : 2 ≤ n}
variable (code : Qn ctx n hn)
def vt (v : G) (c : Fin code.C) : G :=
  v * ctx.z (10 * (c.val + 1) * code.r)
lemma stationPos_shift (g v : G) (c : Fin code.C) :
    vt code (g * v) c = g * vt code v c:=by
  simp [vt,mul_assoc]
lemma Qn.writeBlock_preserves_exch (x : G → Fin n) (v : G)
    (bd : Qd G (ctx.b (2 * code.J) + 1) n hn code.C) (u : G) (c : Fin code.C)
    (hv : code.qA x v) (hbd : bd.Valid ctx code.D code.L)
    (hhead : (code.qB x v).isHead = bd.isHead)
    (hexch : (code.qB x v).upper.exch c = bd.upper.exch c) :
    (code.qY (code.qT x v bd) u c ↔ code.qY x u c) ∧
    (code.qY x u c →
      (code.jv (code.qT x v bd) u c).isHead =
        (code.jv x u c).isHead ∧
      (code.jv (code.qT x v bd) u c).qbj =
        (code.jv x u c).qbj):=by
  obtain ⟨hiff,hother⟩:=code.qaz x v bd u c hv hbd
  refine ⟨hiff,fun hst => ?_⟩
  by_cases hu : u = v * ctx.z (10 * (c.val + 1) * code.r)
  · subst hu
    have hy_fb:=code.jC x v bd hv hbd
    have hy_dec:=code.jD x v bd hv hbd
    rw [code.vN _ v c hy_fb,code.vN x v c hv,
      hy_dec,hhead,hexch]
    exact ⟨rfl,rfl⟩
  · rw [hother hst hu]
    exact ⟨rfl,rfl⟩
lemma qcN (v : G) (c : Fin code.C) :
    ctx.qH v (vt code v c) ≤ code.R:=by
  have h1 : ctx.qH v (vt code v c) = 10 * (c.val + 1) * code.r:=by
    rw [vt,ctx.vj,← ctx.qdN,ctx.qcf]
    rw [show (0 : ℤ) - (10 * ((c.val : ℤ) + 1) * (code.r : ℤ)) =
        -((10 * (c.val + 1) * code.r : ℕ) : ℤ) by push_cast;ring,Int.natAbs_neg]
    exact Int.natAbs_natCast _
  rw [h1,code.hR]
  have hc : c.val + 1 ≤ code.C + 1:=by omega
  nlinarith
lemma qap {x : G → Fin n} {u : G} {c : Fin code.C}
    (hu : code.qY x u c) : ∃ q ∈ ctx.qD u (code.r / 2),x q ≠ ⟨0,by omega⟩:=by
  apply code.v3 x x u c _ hu
  simp
lemma vd (v : G) : ¬ code.qA (qS hn) v :=
  fun h => code.qch v (code.jS _ v h)
lemma code_b_lt_r : code.b < code.r:=by
  have:=code.qex;omega
lemma vv : code.r < code.R:=by
  rw [code.hR]
  have hc : 1 ≤ code.C:=code.hC
  have hr : 0 < code.r:=by have:=code.qex;omega
  nlinarith
lemma qaJ : 100 * code.R < code.D:=by
  rw [code.hD];have:=vv code;have:=code.qex;nlinarith
lemma qes : 10 * code.D < code.L:=by
  rw [code.hL];have:=qaJ code;have:=vv code;nlinarith
lemma code_L_lt_J : 10 * code.L < code.J:=by
  rw [code.hJ];have:=qes code;have:=qaJ code;nlinarith
def qah (c : Fin code.C) (u δ : G) : G :=
  u * (ctx.z (10 * (c.val + 1) * code.r))⁻¹ * δ
lemma qbg (c : Fin code.C) (v δ : G) :
    qah code c (vt code v c) δ = v * δ:=by
  simp [qah,vt,mul_assoc]
lemma qdp (c : Fin code.C) (g u δ : G) :
    qah code c (g * u) δ = g * qah code c u δ:=by
  simp [qah,mul_assoc]
lemma vY (c : Fin code.C) (u δ : G) (hδ : ctx.qH 1 δ ≤ code.L) :
    ctx.qH u (qah code c u δ) ≤ code.L + code.R:=by
  have h1 : ctx.qH u (qah code c u δ) =
      ctx.qH 1 ((ctx.z (10 * (c.val + 1) * code.r))⁻¹ * δ):=by
    rw [qah,mul_assoc,ctx.vj]
  have h2 : ctx.qH 1 ((ctx.z (10 * (c.val + 1) * code.r))⁻¹ * δ) ≤
      ctx.qH 1 (ctx.z (10 * (c.val + 1) * code.r))⁻¹ +
      ctx.qH (ctx.z (10 * (c.val + 1) * code.r))⁻¹
        ((ctx.z (10 * (c.val + 1) * code.r))⁻¹ * δ) :=
    ctx.qJ _ _ _
  have h3 : ctx.qH 1 (ctx.z (10 * (c.val + 1) * code.r))⁻¹ = 10 * (c.val + 1) * code.r:=by
    rw [ctx.qd5,← ctx.qdN,ctx.qcf]
    rw [show (0 : ℤ) - (10 * ((c.val : ℤ) + 1) * (code.r : ℤ)) =
        -((10 * (c.val + 1) * code.r : ℕ) : ℤ) by push_cast;ring,Int.natAbs_neg]
    exact Int.natAbs_natCast _
  have h4 : ctx.qH (ctx.z (10 * (c.val + 1) * code.r))⁻¹
      ((ctx.z (10 * (c.val + 1) * code.r))⁻¹ * δ) = ctx.qH 1 δ :=
    ctx.vj _ _
  have h5 : 10 * (c.val + 1) * code.r ≤ code.R:=by
    rw [code.hR];have hc : c.val + 1 ≤ code.C + 1:=by omega
    calc
      10 * (c.val + 1) * code.r ≤ 100 * (c.val + 1) * code.r:=by nlinarith
      _ ≤ 100 * (code.C + 1) * code.r:=by nlinarith
  omega
noncomputable def jm (c : Fin code.C) (x : G → Fin n) (u : G) :
    Option (Qz G (ctx.b (2 * code.J) + 1)):=by
  classical
  exact if code.qY x u c ∧ (code.jv x u c).isHead then
    some (code.jv x u c).qbj
  else none
lemma qbQ (c : Fin code.C) (g : G) (x : G → Fin n) (u : G) :
    jm code c (shift g x) (g * u) = jm code c x u:=by
  classical
  simp only [jm,code.qco,code.qbC]
lemma qar (c : Fin code.C) (x y : G → Fin n) (u : G)
    (hxy : ∀ g ∈ ctx.qD u (3 * code.r),x g = y g) :
    jm code c x u = jm code c y u:=by
  classical
  have hxy_r : ∀ g ∈ ctx.qD u code.r,x g = y g :=
    fun g hg => hxy g (ctx.jl u (by omega) hg)
  simp only [jm,code.qby x y u c hxy,code.qam x y u c hxy_r]
noncomputable def vF (c : Fin code.C) (x : G → Fin n) (u : G) :
    Fin (ctx.b (2 * code.J) + 1):=by
  classical
  let ctrl:=(ctx.qD u code.J).filter (fun w =>
    w ≠ u ∧ (jm code c x w).isSome)
  exact ∑ w ∈ ctrl,match jm code c x w with
    | some ef => ef.key
    | none => 0
def qai (c : Fin code.C) (x : G → Fin n) (u t : G) : Prop :=
  ∃ ef : Qz G (ctx.b (2 * code.J) + 1),
    jm code c x u = some ef ∧
    ∃ δ : G,ef.instr = some δ ∧
      ctx.qH 1 δ ≤ code.L ∧
      t = qah code c u δ ∧
      50 * code.R < ctx.qH u t ∧
      vF code c x u = ef.guess
def vE (u₁ t₁ u₂ t₂ : G) : Prop :=
  ctx.qH u₁ u₂ ≤ 100 * code.R ∨
  ctx.qH u₁ t₂ ≤ 100 * code.R ∨
  ctx.qH t₁ u₂ ≤ 100 * code.R ∨
  ctx.qH t₁ t₂ ≤ 100 * code.R
def Qv (c : Fin code.C) (x : G → Fin n) (u t : G) : Prop :=
  qai code c x u t ∧
  (∀ u' t' : G,u' ≠ u → qai code c x u' t' → ¬ vE code u t u' t') ∧
  (∀ w : G,jm code c (vp x t (code.jp u .upper)) w = jm code c x w)
lemma qaT {c : Fin code.C} {x : G → Fin n} {u t₁ t₂ : G}
    (h1 : qai code c x u t₁) (h2 : qai code c x u t₂) : t₁ = t₂:=by
  obtain ⟨ef₁,hp₁,δ₁,hi₁,_,ht₁,_,_⟩:=h1
  obtain ⟨ef₂,hp₂,δ₂,hi₂,_,ht₂,_,_⟩:=h2
  rw [hp₁] at hp₂;cases hp₂
  rw [hi₁] at hi₂;cases hi₂
  rw [ht₁,ht₂]
lemma qce {c : Fin code.C} {x : G → Fin n} {u k : G}
    (hu : code.qY x u c)
    (hspare1 : ∀ w : G,
      code.qY (@Function.update G (fun _ => Fin n) (Classical.decEq G)
        x k (x (code.jp u .upper))) w c ↔ code.qY x w c)
    (hspare2 : ∀ w : G,code.qY x w c → k ∉ ctx.qD w code.r) :
    ∀ w : G,jm code c (vp x k (code.jp u .upper)) w =
      jm code c x w:=by
  classical
  set a:=x (code.jp u .upper)
  set x₁:=Function.update x k a
  have hu₁ : code.qY x₁ u c:=(hspare1 u).2 hu
  have hswap : vp x k (code.jp u .upper) =
      Function.update x₁ (code.jp u .upper) (x k):=by
    rw [qc7]
  have h_upd_k : ∀ w : G,jm code c x₁ w = jm code c x w:=by
    intro w
    by_cases hw : code.qY x w c
    · have hw₁ : code.qY x₁ w c:=(hspare1 w).2 hw
      have hagree : ∀ g ∈ ctx.qD w code.r,x₁ g = x g:=by
        intro g hg
        have hgk : g ≠ k:=fun heq => by rw [heq] at hg;exact hspare2 w hw hg
        exact Function.update_of_ne hgk a x
      have hdec:=code.qam x₁ x w c hagree
      simp [jm,hw,hw₁,hdec]
    · have hw₁ : ¬ code.qY x₁ w c:=fun h => hw ((hspare1 w).1 h)
      simp [jm,hw,hw₁]
  intro w
  rw [hswap,← h_upd_k w]
  obtain ⟨hst,hoth,hself⟩:=code.qbs x₁ u c .upper (x k) hu₁
  change jm code c (Function.update x₁ (code.jp u .upper) (x k)) w =
    jm code c x₁ w
  by_cases hw : code.qY x₁ w c
  · have hw' : code.qY (Function.update x₁ (code.jp u .upper) (x k)) w c :=
      (hst w c).2 hw
    by_cases hwu : w = u
    · subst hwu
      simp only [jm,hw,hw',true_and,hself,QB.vP]
    · have hdec:=hoth w c hw (Or.inl hwu)
      simp only [jm,hw,hw',true_and,hdec]
  · have hw' : ¬ code.qY (Function.update x₁ (code.jp u .upper) (x k)) w c :=
      fun h => hw ((hst w c).1 h)
    simp [jm,hw,hw']
structure Vt (G : Type) (keyMod : ℕ) where
  key : Fin keyMod
  guess : Fin keyMod
  qet : G
  deriving DecidableEq
noncomputable def jo (x : G → Fin n) (v : G) :
    Option (Vt G (ctx.b (2 * code.J) + 1)):=by
  classical
  exact if code.qA x v then
    match (code.qB x v).upper.jk with
    | some δ =>
      if code.D / 2 ≤ ctx.qH 1 δ ∧ ctx.qH 1 δ ≤ code.D then
        some { key:=(code.qB x v).upper.v7
               guess:=(code.qB x v).upper.vy
               qet:=δ }
      else none
    | none => none
  else none
lemma qbN (g : G) (x : G → Fin n) (v : G) :
    jo code (shift g x) (g * v) = jo code x v:=by
  classical
  simp only [jo,code.vA,code.vB]
noncomputable def js (x : G → Fin n) (v : G) :
    Fin (ctx.b (2 * code.J) + 1):=by
  classical
  let ctrl:=(ctx.qD v code.J).filter (fun w =>
    w ≠ v ∧ (jo code x w).isSome)
  exact ∑ w ∈ ctrl,match jo code x w with
    | some mf => mf.key
    | none => 0
def jN (x : G → Fin n) (v w : G) : Prop :=
  ∃ mf : Vt G (ctx.b (2 * code.J) + 1),
    jo code x v = some mf ∧
    w = v * mf.qet ∧
    js code x v = mf.guess
lemma vi {x : G → Fin n} {v w : G} (h : jN code x v w) :
    code.D / 2 ≤ ctx.qH v w ∧ ctx.qH v w ≤ code.D:=by
  classical
  obtain ⟨mf,hp,rfl,_⟩:=h
  simp only [jo] at hp
  split_ifs at hp with hfb
  cases hm : (code.qB x v).upper.jk with
  | none => simp [hm] at hp
  | some δ =>
    simp only [hm] at hp
    split_ifs at hp with hd
    cases hp
    rw [ctx.vj]
    exact hd
lemma vx {x : G → Fin n} {v w : G} (h : jN code x v w) :
    code.qA x v:=by
  classical
  obtain ⟨mf,hp,_,_⟩:=h
  simp only [jo] at hp
  split_ifs at hp with hfb
  exact hfb
lemma jq {x : G → Fin n} {v : G} (hfb : code.qA x v) :
    jo code x v =
      match (code.qB x v).upper.jk with
      | some δ =>
        if code.D / 2 ≤ ctx.qH 1 δ ∧ ctx.qH 1 δ ≤ code.D then
          some { key:=(code.qB x v).upper.v7
                 guess:=(code.qB x v).upper.vy
                 qet:=δ }
        else none
      | none => none:=by
  classical
  simp only [jo,hfb,↓reduceIte]
lemma jr {x : G → Fin n} {v : G} (hfb : ¬ code.qA x v) :
    jo code x v = none:=by
  classical
  simp only [jo,hfb,↓reduceIte]
lemma vC {x : G → Fin n} {v w₁ w₂ : G}
    (h1 : jN code x v w₁) (h2 : jN code x v w₂) : w₁ = w₂:=by
  obtain ⟨mf₁,hp₁,hw₁,_⟩:=h1
  obtain ⟨mf₂,hp₂,hw₂,_⟩:=h2
  rw [hp₁] at hp₂;cases hp₂
  rw [hw₁,hw₂]
def jF (v₁ w₁ v₂ w₂ : G) : Prop :=
  ctx.qH v₁ v₂ ≤ 10 * code.D ∨
  ctx.qH v₁ w₂ ≤ 10 * code.D ∨
  ctx.qH w₁ v₂ ≤ 10 * code.D ∨
  ctx.qH w₁ w₂ ≤ 10 * code.D
def qU (x : G → Fin n) (v w : G) : Prop :=
  code.qA x v ∧
  (code.qB x v).isHead = true ∧
  (code.qB x v).jH = none ∧
  (code.qB x v).upper.jx = true ∧
  (∀ g ∈ ctx.qD w (20 * code.R),x g = ⟨0,by omega⟩)
def qZ (x : G → Fin n) (v w : G) : Prop :=
  code.qA x v ∧
  (code.qB x v).isHead = false ∧
  (code.qB x v).jH = some (v⁻¹ * w) ∧
  (code.qB x v).upper.jx = false ∧
  code.qA x w ∧
  (code.qB x w).isHead = true ∧
  (code.qB x w).jM = some (w⁻¹ * v) ∧
  (code.qB x w).jH = none ∧
  (code.qB x w).upper = jB G (ctx.b (2 * code.J) + 1) n hn code.C ∧
  (code.qB x w).lower = jB G (ctx.b (2 * code.J) + 1) n hn code.C ∧
  (∀ g ∈ ctx.qD w (20 * code.R),g ∉ ctx.qD w code.R → x g = ⟨0,by omega⟩)
lemma jV {x : G → Fin n} {v w : G}
    (he : qU code x v w) : ¬ qZ code x v w:=by
  intro hc
  have h1:=he.2.1
  have h2:=hc.2.1
  rw [h1] at h2
  cases h2
noncomputable def qQ (x : G → Fin n) (v w : G) : G → Fin n:=by
  classical
  exact if qU code x v w then
    let bd:=(code.qB x v).jR (v⁻¹ * w)
    code.qX (code.qT x v bd) w (w⁻¹ * v)
  else if qZ code x v w then
    let bd:=(code.qB x v).jI
    code.jG (code.qT x v bd) w
  else x
def Qo (x : G → Fin n) (v w : G) : Prop :=
  jN code x v w ∧
  (qU code x v w ∨ qZ code x v w) ∧
  (∀ v' w' : G,v' ≠ v → jN code x v' w' → ¬ jF code v w v' w') ∧
  (∀ u : G,jo code (qQ code x v w) u = jo code x u)
lemma qaR {x : G → Fin n} {v w : G}
    (hext : qU code x v w)
    (hdist : code.D / 2 ≤ ctx.qH v w ∧ ctx.qH v w ≤ code.D)
    (hempty22 : ∀ g ∈ ctx.qD w (22 * code.R),x g = ⟨0,by omega⟩) :
    ∀ u : G,jo code (qQ code x v w) u = jo code x u:=by
  classical
  have hR_lt:=qaJ code
  set bd:=(code.qB x v).jR (v⁻¹ * w)
  set x₁:=code.qT x v bd
  have hvalid : bd.Valid ctx code.D code.L :=
    (code.jn x v hext.1).jR (by rwa [ctx.jT])
  have hm : qQ code x v w = code.qX x₁ w (w⁻¹ * v):=by
    simp [qQ,hext,bd,x₁]
  have hpred : code.D / 2 ≤ ctx.qH 1 (w⁻¹ * v) ∧ ctx.qH 1 (w⁻¹ * v) ≤ code.D:=by
    rw [ctx.jT,ctx.qK];exact hdist
  have hempty1 : ∀ g ∈ ctx.qD w (22 * code.R),x₁ g = ⟨0,by omega⟩:=by
    intro g hg
    have hout : g ∉ ctx.qD v code.R:=by
      rw [ctx.qO] at hg ⊢
      have:=ctx.qJ v g w
      rw [ctx.qK g w] at this
      have hd_lo : code.D / 2 ≤ ctx.qH v w:=hdist.1
      have hD_pos : 200 * code.R < code.D:=by
        rw [code.hD];have:=vv code;have:=code.qex;nlinarith
      have hR_pos : 0 < code.R:=by
        have:=vv code;omega
      omega
    exact (code.jt x v bd g hout).trans (hempty22 g hg)
  have hfb_x₁_w : ¬ code.qA x₁ w:=by
    intro hfb
    obtain ⟨q,hq_ball,hq_live⟩:=code.jO x₁ x₁ w (by simp)
      (code.jS x₁ w hfb)
    rw [ctx.qO] at hq_ball
    have:=vv code
    exact hq_live (hempty1 q (by rw [ctx.qO];omega))
  have hproj1 : ∀ u : G,jo code x₁ u = jo code x u:=by
    intro u
    by_cases huv : u = v
    · subst huv
      have hfb1 : code.qA x₁ u:=code.jC x u bd hext.1 hvalid
      have hdec1 : code.qB x₁ u = bd:=code.jD x u bd hext.1 hvalid
      rw [jq code hfb1,jq code hext.1,hdec1]
      rfl
    · have hfb:=code.vk x v bd u hext.1 hvalid huv
      by_cases hu : code.qA x u
      · have hfb1 : code.qA x₁ u:=hfb.2 hu
        have hdec : code.qB x₁ u = code.qB x u :=
          code.va x v bd u hext.1 hvalid hu huv
        rw [jq code hfb1,jq code hu,hdec]
      · have hfb1 : ¬ code.qA x₁ u:=fun h => hu (hfb.1 h)
        rw [jr code hfb1,jr code hu]
  intro u
  rw [hm,← hproj1 u]
  by_cases huw : u = w
  · subst huw
    have ⟨hfb_w,hdec_w⟩:=code.jQ x₁ u (u⁻¹ * v)
      (fun g hg => hempty1 g (ctx.jl u (by omega) hg)) hpred.1 hpred.2
    rw [jq code hfb_w,jr code hfb_x₁_w,hdec_w]
    rfl
  · have hfb:=code.vM x₁ w (w⁻¹ * v) u hempty1 hpred.1 hpred.2 huw
    by_cases hu : code.qA x₁ u
    · have hdec:=code.vJ x₁ w (w⁻¹ * v) u hempty1
        hpred.1 hpred.2 hu huw
      rw [jq code (hfb.2 hu),jq code hu,hdec]
    · rw [jr code (fun h => hu (hfb.1 h)),jr code hu]
lemma qaN {x : G → Fin n} {v w : G}
    (hcon : qZ code x v w)
    (hdist : code.D / 2 ≤ ctx.qH v w ∧ ctx.qH v w ≤ code.D)
    (hempty22 : ∀ g ∈ ctx.qD w (22 * code.R),g ∉ ctx.qD w code.R → x g = ⟨0,by omega⟩) :
    ∀ u : G,jo code (qQ code x v w) u = jo code x u:=by
  classical
  have hR_lt:=qaJ code
  have hr_lt:=vv code
  have hne_ext : ¬ qU code x v w :=
    fun he => jV code he hcon
  set bd:=(code.qB x v).jI
  set x₁:=code.qT x v bd
  have hvalid : bd.Valid ctx code.D code.L:=(code.jn x v hcon.1).jI
  have hm : qQ code x v w = code.jG x₁ w:=by
    simp [qQ,hne_ext,hcon,bd,x₁]
  have hempty1 : ∀ g ∈ ctx.qD w (22 * code.R),g ∉ ctx.qD w code.R →
      x₁ g = ⟨0,by omega⟩:=by
    intro g hg hout_w
    have hout_v : g ∉ ctx.qD v code.R:=by
      rw [ctx.qO] at hg ⊢
      have:=ctx.qJ v g w
      rw [ctx.qK g w] at this;omega
    rw [show x₁ g = x g from code.jt x v bd g hout_v]
    exact hempty22 g hg hout_w
  have hproj1 : ∀ u : G,jo code x₁ u = jo code x u:=by
    intro u
    by_cases huv : u = v
    · subst huv
      have hfb1 : code.qA x₁ u:=code.jC x u bd hcon.1 hvalid
      have hdec1 : code.qB x₁ u = bd:=code.jD x u bd hcon.1 hvalid
      rw [jq code hfb1,jq code hcon.1,hdec1]
      rfl
    · have hfb:=code.vk x v bd u hcon.1 hvalid huv
      by_cases hu : code.qA x u
      · have hfb1 : code.qA x₁ u:=hfb.2 hu
        have hdec : code.qB x₁ u = code.qB x u :=
          code.va x v bd u hcon.1 hvalid hu huv
        rw [jq code hfb1,jq code hu,hdec]
      · have hfb1 : ¬ code.qA x₁ u:=fun h => hu (hfb.1 h)
        rw [jr code hfb1,jr code hu]
  have hvw : w ≠ v:=by intro heq;subst heq;rw [ctx.vf] at hdist;omega
  have hfb_x₁_w : code.qA x₁ w :=
    (code.vk x v bd w hcon.1 hvalid hvw).2 hcon.2.2.2.2.1
  intro u
  rw [hm,← hproj1 u]
  by_cases huw : u = w
  · subst huw
    have hdec_w : code.qB x₁ u = code.qB x u :=
      code.va x v bd u hcon.1 hvalid hcon.2.2.2.2.1 hvw
    have hnot_fb : ¬ code.qA (code.jG x₁ u) u:=by
      intro hfb
      obtain ⟨q,hq_ball,hq_live⟩ :=
        code.jO (code.jG x₁ u) (code.jG x₁ u) u
          (by simp) (code.jS _ u hfb)
      rw [ctx.qO] at hq_ball
      exact hq_live (code.jX x₁ u q (by rw [ctx.qO];omega))
    rw [jr code hnot_fb,jq code hfb_x₁_w,
      hdec_w,hcon.2.2.2.2.2.2.2.2.1]
    rfl
  · have hfb:=code.qaj x₁ w u hfb_x₁_w hempty1 huw
    by_cases hu : code.qA x₁ u
    · have hdec:=code.qab x₁ w u hfb_x₁_w hempty1 hu huw
      rw [jq code (hfb.2 hu),jq code hu,hdec]
    · rw [jr code (fun h => hu (hfb.1 h)),jr code hu]
def qbn (chain : ℤ → G) (p m : ℤ) : G × Track :=
  if 0 ≤ m then (chain (p + m),.upper) else (chain (p + (-1 - m)),.lower)
def vl (x : G → Fin n) (v : G) (tr : Track) :
    Qp G (ctx.b (2 * code.J) + 1) n hn code.C :=
  match tr with
  | .upper => (code.qB x v).upper
  | .lower => (code.qB x v).lower
def qI (x : G → Fin n) (chain : ℤ → G) (p m : ℤ) :
    Qp G (ctx.b (2 * code.J) + 1) n hn code.C :=
  let s:=qbn chain p m
  vl code x s.1 s.2
def qaD (x : G → Fin n) (chain : ℤ → G) (p : ℤ) : Prop :=
  (∀ i j : ℤ,p ≤ i → p ≤ j → i ≠ j → chain i ≠ chain j) ∧
  (∀ i : ℤ,p ≤ i → code.qA x (chain i)) ∧
  (∀ i : ℤ,p ≤ i → (code.qB x (chain i)).isHead = decide (i = p)) ∧
  (∀ i : ℤ,p ≤ i → (code.qB x (chain i)).jM =
      some ((chain i)⁻¹ * chain (i + 1))) ∧
  (∀ i : ℤ,p ≤ i → (code.qB x (chain i)).jH =
      if i = p then none else some ((chain i)⁻¹ * chain (i - 1)))
def qW (Qf : Fin code.C → (G → Fin n) → (G → Fin n))
    (cs : List (Fin code.C)) (x : G → Fin n) : G → Fin n :=
  cs.foldl (fun y c => Qf c y) x
lemma qbU (Qf : Fin code.C → (G → Fin n) → (G → Fin n))
    (cs₁ cs₂ : List (Fin code.C)) (x : G → Fin n) :
    qW code Qf (cs₁ ++ cs₂) x =
      qW code Qf cs₂ (qW code Qf cs₁ x):=by
  simp [qW,List.foldl_append]
lemma qaK (Qf : Fin code.C → (G → Fin n) → (G → Fin n))
    (hinv : ∀ c y,Qf c (Qf c y) = y) (cs : List (Fin code.C)) (x : G → Fin n) :
    qW code Qf cs.reverse (qW code Qf cs x) = x:=by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    rw [List.reverse_cons,qbU]
    change Qf c (qW code Qf cs.reverse
      (qW code Qf cs (Qf c x))) = x
    rw [ih (Qf c x),hinv]
end DerivedCode
def QH {G : Type} [Group G] {ctx : Qa G} {n : ℕ} {hn : 2 ≤ n}
    (code : Qn ctx n hn) (T : (G → Fin n) → (G → Fin n)) : Prop :=
  ∀ (x y : G → Fin n) (Keep : Set G),
    (∀ g : G,(∀ v : G,(code.qA x v ∨ code.qA y v) → v ∉ Keep →
      g ∉ ctx.qD v code.R) → x g = y g) →
    (∀ v w : G,(code.qA x v ∨ code.qA y v) →
      (code.qA x w ∨ code.qA y w) →
      v ∈ Keep → w ∉ Keep → code.D + 22 * code.R < ctx.qH v w) →
    ∀ g : G,(∀ v : G,(code.qA x v ∨ code.qA y v) → v ∉ Keep →
      g ∉ ctx.qD v code.R) → T x g = T y g
lemma QH.comp {G : Type} [Group G] {ctx : Qa G} {n : ℕ} {hn : 2 ≤ n}
    {code : Qn ctx n hn} {T₁ T₂ : (G → Fin n) → (G → Fin n)}
    (h₁ : QH code T₁) (h₂ : QH code T₂)
    (hfb : ∀ z v,code.qA (T₁ z) v ↔ code.qA z v) :
    QH code (T₂ ∘ T₁):=by
  intro x y Keep hxy qc2 g hg
  apply h₂ (T₁ x) (T₁ y) Keep
  · intro g' hg'
    exact h₁ x y Keep hxy qc2 g' (fun v hv => hg' v (by simpa [hfb] using hv))
  · intro v w hv hw
    exact qc2 v w (by simpa [hfb] using hv) (by simpa [hfb] using hw)
  · intro v hv
    exact hg v (by simpa [hfb] using hv)
lemma QH.iterate {G : Type} [Group G] {ctx : Qa G} {n : ℕ} {hn : 2 ≤ n}
    {code : Qn ctx n hn} {T : (G → Fin n) → (G → Fin n)}
    (hT : QH code T)
    (hfb : ∀ z v,code.qA (T z) v ↔ code.qA z v) (k : ℕ) :
    QH code (T^[k]):=by
  have hfb_iter : ∀ m z v,code.qA (T^[m] z) v ↔ code.qA z v:=by
    intro m;induction m with
    | zero => intro z v;rfl
    | succ m ihm => intro z v;simp only [Function.iterate_succ_apply',hfb,ihm]
  induction k with
  | zero => intro x y Keep hxy _ g hg;exact hxy g hg
  | succ k ih =>
    simpa only [Function.iterate_succ'] using ih.comp hT (hfb_iter k)
structure Qg {G : Type} [Group G] (ctx : Qa G) {n : ℕ} {hn : 2 ≤ n}
    (code : Qn ctx n hn) where
  Qf : Fin code.C → (G → Fin n) → (G → Fin n)
  S : (G → Fin n) → (G → Fin n)
  QG : (G → Fin n) → (G → Fin n)
  P : (G → Fin n) → (G → Fin n)
  F : (G → Fin n) → (G → Fin n)
  Qt : (G → Fin n) → (G → Fin n)
  qdO : ℕ
  qdC : ℕ
  qeL : ℕ
  qel : ℕ
  VZ : ∀ x : G → Fin n,
    F x = (S ∘ P)^[code.K] (S (qW code Qf (List.finRange code.C) x))
  QZ : ∀ x : G → Fin n,
    Qt x = qW code Qf (List.finRange code.C).reverse
      (QG ((P ∘ QG)^[code.K] x))
  QS : ∀ c : Fin code.C,∀ x : G → Fin n,Qf c (Qf c x) = x
  Vm : ∀ x : G → Fin n,QG (S x) = x
  Vp : ∀ x : G → Fin n,S (QG x) = x
  Vh : ∀ x : G → Fin n,P (P x) = x
  Vy : ∀ c : Fin code.C,Qh ctx (Qf c) qdO
  V4 : Qh ctx S qdC
  VO : Qh ctx QG qdC
  V5 : Qh ctx P qeL
  VN : Qh ctx F qel
  Vi : Qh ctx Qt qel
  Vx : ∀ c : Fin code.C,∀ g : G,∀ x : G → Fin n,
    Qf c (shift g x) = shift g (Qf c x)
  VR : ∀ g : G,∀ x : G → Fin n,S (shift g x) = shift g (S x)
  Vz : ∀ g : G,∀ x : G → Fin n,QG (shift g x) = shift g (QG x)
  VT : ∀ g : G,∀ x : G → Fin n,P (shift g x) = shift g (P x)
  Vk : ∀ c : Fin code.C,Qf c (qS hn) = qS hn
  Q4 : S (qS hn) = qS hn
  Vr : QG (qS hn) = qS hn
  Vq : P (qS hn) = qS hn
  Qy : ∀ c : Fin code.C,Qe hn (Qf c)
  QO : Qe hn S
  QF : Qe hn QG
  Qr : Qe hn P
  VE : ∀ c : Fin code.C,∀ x : G → Fin n,∀ u t : G,
    Qv code c x u t →
    Qf c x t = x (code.jp u .upper) ∧
    Qf c x (code.jp u .upper) = x t
  QK : ∀ c : Fin code.C,∀ x : G → Fin n,∀ g : G,
    (∀ u t : G,Qv code c x u t → g ≠ t ∧ g ≠ code.jp u .upper) →
    Qf c x g = x g
  Vb : ∀ x : G → Fin n,∀ v : G,
    code.jE (S x) v ↔ code.jE x v
  QT : ∀ x : G → Fin n,∀ v : G,
    code.qA (S x) v ↔ code.qA x v
  QV : ∀ x : G → Fin n,∀ g : G,
    (∀ v : G,code.qA x v → g ∉ ctx.qD v code.R) → S x g = x g
  Ve : ∀ x : G → Fin n,∀ v : G,
    code.qA x v →
    (code.qB (S x) v).isHead = (code.qB x v).isHead ∧
    (code.qB (S x) v).jM = (code.qB x v).jM ∧
    (code.qB (S x) v).jH = (code.qB x v).jH
  Q2 : ∀ x : G → Fin n,∀ v : G,
    code.jE (QG x) v ↔ code.jE x v
  QL : ∀ x : G → Fin n,∀ v : G,
    code.qA (QG x) v ↔ code.qA x v
  QM : ∀ x : G → Fin n,∀ g : G,
    (∀ v : G,code.qA x v → g ∉ ctx.qD v code.R) → QG x g = x g
  Q7 : ∀ x : G → Fin n,∀ v : G,
    code.qA x v →
    (code.qB (QG x) v).isHead = (code.qB x v).isHead ∧
    (code.qB (QG x) v).jM = (code.qB x v).jM ∧
    (code.qB (QG x) v).jH = (code.qB x v).jH
  VB : ∀ x : G → Fin n,∀ chain : ℤ → G,∀ p m : ℤ,
    qaD code x chain p →
    qI code (S x) chain p m = qI code x chain p (m + 10 * code.W)
  Vl : ∀ x : G → Fin n,∀ chain : ℤ → G,∀ p m : ℤ,
    qaD code x chain p →
    qI code (QG x) chain p m = qI code x chain p (m - 10 * code.W)
  Vn : QH code S
  Vd : QH code QG
  Qq : ∀ x : G → Fin n,∀ v w : G,
    Qo code x v w →
    ∀ g : G,(g ∈ ctx.qD v code.R ∨ g ∈ ctx.qD w code.R) →
      P x g = qQ code x v w g
  Qu : ∀ x : G → Fin n,∀ g : G,
    (∀ v w : G,Qo code x v w → ¬ (g ∈ ctx.qD v code.R ∨ g ∈ ctx.qD w code.R)) →
    P x g = x g
section DerivedLayer
variable {G : Type} [Group G] {ctx : Qa G} {n : ℕ} {hn : 2 ≤ n}
variable {code : Qn ctx n hn} (lay : Qg ctx code)
def Qg.E (x : G → Fin n) : G → Fin n :=
  qW code lay.Qf (List.finRange code.C) x
def Qg.QQ (x : G → Fin n) : G → Fin n :=
  qW code lay.Qf (List.finRange code.C).reverse x
lemma Qg.VD (x : G → Fin n) : lay.QQ (lay.E x) = x :=
  qaK code lay.Qf lay.QS _ x
lemma Qg.Va (x : G → Fin n) : lay.E (lay.QQ x) = x:=by
  have h:=qaK code lay.Qf lay.QS
    (List.finRange code.C).reverse x
  simpa [Qg.E,Qg.QQ] using h
private lemma qb4 {α : Type*} {f g : α → α}
    (h : ∀ x,g (f x) = x) (k : ℕ) (x : α) : g^[k] (f^[k] x) = x:=by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply,ih (f x),h]
lemma Qg.Q8 (x : G → Fin n) : lay.Qt (lay.F x) = x:=by
  rw [lay.QZ,lay.VZ]
  have h1 : (lay.P ∘ lay.QG)^[code.K] ((lay.S ∘ lay.P)^[code.K]
      (lay.S (qW code lay.Qf (List.finRange code.C) x))) =
      lay.S (qW code lay.Qf (List.finRange code.C) x) :=
    qb4 (fun y => by simp [lay.Vm,lay.Vh]) code.K _
  rw [h1,lay.Vm]
  exact lay.VD x
lemma Qg.VK (x : G → Fin n) : lay.F (lay.Qt x) = x:=by
  rw [lay.VZ,lay.QZ]
  change (lay.S ∘ lay.P)^[code.K] (lay.S (lay.E (lay.QQ
    (lay.QG ((lay.P ∘ lay.QG)^[code.K] x))))) = x
  rw [lay.Va,lay.Vp]
  exact qb4 (fun y => by simp [lay.Vp,lay.Vh]) code.K _
lemma Qg.VU : Continuous lay.F:=qaP lay.VN
lemma Qg.Finv_continuous : Continuous lay.Qt:=qaP lay.Vi
private lemma qbZ (cs : List (Fin code.C)) (g : G) (x : G → Fin n) :
    qW code lay.Qf cs (shift g x) =
      shift g (qW code lay.Qf cs x):=by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    simp only [qW,List.foldl_cons,lay.Vx]
    exact ih (lay.Qf c x)
private lemma qb9 (cs : List (Fin code.C)) :
    qW code lay.Qf cs (qS hn) = qS hn:=by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [qW,List.foldl_cons,lay.Vk]
    exact ih
private lemma qaL (cs : List (Fin code.C)) :
    Qe hn (qW code lay.Qf cs):=by
  induction cs with
  | nil => exact qax hn
  | cons c cs ih =>
    exact ju hn ih (lay.Qy c)
private lemma qdS {f : (G → Fin n) → (G → Fin n)}
    (hf : ∀ g x,f (shift g x) = shift g (f x)) (k : ℕ) (g : G) (x : G → Fin n) :
    f^[k] (shift g x) = shift g (f^[k] x):=by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,hf,ih]
private lemma qeb {α : Type*} {f : α → α} {z : α}
    (hf : f z = z) (k : ℕ) : f^[k] z = z:=by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply,hf,ih]
lemma Qg.V6 (g : G) (x : G → Fin n) : lay.F (shift g x) = shift g (lay.F x):=by
  rw [lay.VZ,lay.VZ,qbZ,lay.VR]
  exact qdS (fun h y => by simp [lay.VR,lay.VT]) code.K g _
lemma Qg.V1 (g : G) (x : G → Fin n) :
    lay.Qt (shift g x) = shift g (lay.Qt x):=by
  rw [lay.QZ,lay.QZ]
  rw [qdS (fun h y => by simp [lay.VT,lay.Vz]) code.K g x,
    lay.Vz,qbZ]
lemma Qg.Qad : lay.F (qS hn) = qS hn:=by
  rw [lay.VZ,qb9,lay.Q4]
  exact qeb (by simp [lay.Vq,lay.Q4]) code.K
lemma Qg.V7 : lay.Qt (qS hn) = qS hn:=by
  rw [lay.QZ,qeb (by simp [lay.Vr,lay.Vq]) code.K,
    lay.Vr,qb9]
lemma Qg.VH : Qe hn lay.F:=by
  rw [show lay.F = (lay.S ∘ lay.P)^[code.K] ∘ lay.S ∘ qW code lay.Qf (List.finRange code.C)
    from funext lay.VZ]
  exact ju hn
    (jW hn
      (ju hn lay.QO lay.Qr) code.K)
    (ju hn lay.QO (qaL lay _))
lemma Qg.Vw : Qe hn lay.Qt:=by
  rw [show lay.Qt = qW code lay.Qf (List.finRange code.C).reverse ∘
      lay.QG ∘ (lay.P ∘ lay.QG)^[code.K] from funext lay.QZ]
  exact ju hn (qaL lay _)
    (ju hn lay.QF
      (jW hn
        (ju hn lay.Qr lay.QF) code.K))
lemma Qg.VJ {c : Fin code.C} {x : G → Fin n} {g₁ g₂ : G}
    (h1 : lay.Qf c x g₁ ≠ x g₁) (h2 : lay.Qf c x g₂ ≠ x g₂) (hne : g₁ ≠ g₂) :
    20 * code.R < ctx.qH g₁ g₂:=by
  have hex : ∀ g,lay.Qf c x g ≠ x g →
      ∃ u t : G,Qv code c x u t ∧ (g = t ∨ g = code.jp u .upper):=by
    intro g hg
    by_contra hno
    push Not at hno
    exact hg (lay.QK c x g hno)
  obtain ⟨u₁,t₁,hs₁,hg₁⟩:=hex g₁ h1
  obtain ⟨u₂,t₂,hs₂,hg₂⟩:=hex g₂ h2
  have hr_lt:=vv code
  by_cases hu : u₁ = u₂
  · subst hu
    have ht : t₁ = t₂:=qaT code hs₁.1 hs₂.1
    subst ht
    obtain ⟨_,_,_,_,_,_,hgt,_⟩:=hs₁.1
    have hc:=code.vo u₁ .upper
    have hdist : 49 * code.R < ctx.qH t₁ (code.jp u₁ .upper):=by
      have htri:=ctx.qJ u₁ (code.jp u₁ .upper) t₁
      rw [ctx.qK (code.jp u₁ .upper) t₁] at htri
      omega
    rcases hg₁ with rfl | rfl <;> rcases hg₂ with rfl | rfl
    · exact absurd rfl hne
    · omega
    · rw [ctx.qK];omega
    · exact absurd rfl hne
  · have hnc:=hs₁.2.1 u₂ t₂ (Ne.symm hu) hs₂.1
    simp only [vE,not_or,not_le] at hnc
    have hc₁:=code.vo u₁ .upper
    have hc₂:=code.vo u₂ .upper
    rcases hg₁ with rfl | rfl <;> rcases hg₂ with rfl | rfl
    · omega
    · have h1':=ctx.qJ g₁ (code.jp u₂ .upper) u₂
      rw [ctx.qK (code.jp u₂ .upper) u₂] at h1';omega
    · have h1':=ctx.qJ u₁ (code.jp u₁ .upper) g₂
      omega
    · have h1':=ctx.qJ u₁ (code.jp u₁ .upper) (code.jp u₂ .upper)
      have h2':=ctx.qJ u₁ (code.jp u₂ .upper) u₂
      rw [ctx.qK (code.jp u₂ .upper) u₂] at h2';omega
lemma Qg.QW (c : Fin code.C) (x : G → Fin n) (v : G) :
    ((ctx.qD v (10 * code.R)).filter (fun g =>
      @decide (lay.Qf c x g ≠ x g) (Classical.propDecidable _))).card ≤ 1:=by
  classical
  refine Finset.card_le_one.2 fun g₁ hg₁ g₂ hg₂ => ?_
  by_contra hne
  simp only [Finset.mem_filter,decide_eq_true_eq,ctx.qO] at hg₁ hg₂
  have qc2:=lay.VJ hg₁.2 hg₂.2 hne
  have htri:=ctx.qJ g₁ v g₂
  rw [ctx.qK g₁ v] at htri
  omega
private lemma v2 (cs : List (Fin code.C)) (x : G → Fin n) (v : G) :
    ((ctx.qD v (10 * code.R)).filter (fun g =>
      @decide (qW code lay.Qf cs x g ≠ x g)
        (Classical.propDecidable _))).card ≤ cs.length:=by
  classical
  induction cs generalizing x with
  | nil => simp [qW]
  | cons c cs ih =>
    simp only [qW,List.foldl_cons,List.length_cons]
    have hsub : (ctx.qD v (10 * code.R)).filter (fun g =>
        @decide (qW code lay.Qf cs (lay.Qf c x) g ≠ x g)
          (Classical.propDecidable _)) ⊆
      (ctx.qD v (10 * code.R)).filter (fun g =>
        @decide (qW code lay.Qf cs (lay.Qf c x) g ≠ lay.Qf c x g)
          (Classical.propDecidable _)) ∪
      (ctx.qD v (10 * code.R)).filter (fun g =>
        @decide (lay.Qf c x g ≠ x g) (Classical.propDecidable _)):=by
      intro g hg
      simp only [Finset.mem_filter,Finset.mem_union,decide_eq_true_eq] at hg ⊢
      by_cases he : lay.Qf c x g = x g
      · left;exact ⟨hg.1,by rw [he];exact hg.2⟩
      · right;exact ⟨hg.1,he⟩
    calc
      _ ≤ _:=Finset.card_le_card hsub
      _ ≤ _ + _:=Finset.card_union_le _ _
      _ ≤ cs.length + 1:=Nat.add_le_add (ih (lay.Qf c x)) (lay.QW c x v)
lemma Qg.Q1 (x : G → Fin n) (v : G) :
    ((ctx.qD v (10 * code.R)).filter (fun g =>
      @decide (lay.E x g ≠ x g) (Classical.propDecidable _))).card ≤ code.C:=by
  have h:=v2 lay (List.finRange code.C) x v
  rw [List.length_finRange] at h
  exact h
lemma Qg.QJ (x : G → Fin n) (v : G) :
    ((ctx.qD v (10 * code.R)).filter (fun g =>
      @decide (lay.QQ x g ≠ x g) (Classical.propDecidable _))).card ≤ code.C:=by
  have h:=v2 lay (List.finRange code.C).reverse x v
  rw [List.length_reverse,List.length_finRange] at h
  exact h
private lemma qak (cs : List (Fin code.C)) (hlen : cs.length ≤ code.C)
    (x : G → Fin n) (g : G) (hg : qW code lay.Qf cs x g ≠ x g) :
    ∃ q : G,x q ≠ ⟨0,by omega⟩ ∧ ctx.qH g q ≤ code.L + 2 * code.R:=by
  classical
  induction cs using List.reverseRecOn with
  | nil => exact absurd rfl hg
  | append_singleton cs c ih =>
    rw [qbU] at hg
    simp only [qW,List.foldl_cons,List.foldl_nil] at hg
    set y:=qW code lay.Qf cs x
    have hcs_len : cs.length ≤ code.C:=by simp at hlen;omega
    by_cases hy : y g ≠ x g
    · exact ih hcs_len hy
    · push Not at hy
      have hlast : lay.Qf c y g ≠ y g:=by rwa [hy]
      have hex : ∃ u t : G,Qv code c y u t ∧
          (g = t ∨ g = code.jp u .upper):=by
        by_contra hno;push Not at hno;exact hlast (lay.QK c y g hno)
      obtain ⟨u,t,hs,hgt⟩:=hex
      obtain ⟨ef,hp,δ,_,hδ,ht,_,_⟩:=hs.1
      simp only [jm] at hp
      split_ifs at hp with hst
      have hr_lt:=vv code
      have hcard : ((ctx.qD u (code.r / 2)).filter (fun h =>
          @decide (x h ≠ y h) (Classical.propDecidable _))).card ≤ code.C:=by
        calc
          _ ≤ ((ctx.qD u (10 * code.R)).filter (fun h =>
                @decide (y h ≠ x h) (Classical.propDecidable _))).card:=by
              refine Finset.card_le_card fun h hh => ?_
              simp only [Finset.mem_filter,decide_eq_true_eq,ctx.qO] at hh ⊢
              exact ⟨by omega,Ne.symm hh.2⟩
          _ ≤ cs.length:=v2 lay cs x u
          _ ≤ code.C:=hcs_len
      obtain ⟨q,hq_ball,hq_live⟩:=code.v3 x y u c hcard hst.1
      refine ⟨q,hq_live,?_⟩
      have hdu : ctx.qH g u ≤ code.L + code.R:=by
        rcases hgt with rfl | rfl
        · rw [ht,ctx.qK];exact vY code c u δ hδ
        · rw [ctx.qK]
          exact le_trans (code.vo u .upper) (by omega)
      rw [ctx.qO] at hq_ball
      have htri:=ctx.qJ g u q
      omega
lemma Qg.Q3 {x : G → Fin n} {g : G} (hg : lay.E x g ≠ x g) :
    ∃ q : G,x q ≠ ⟨0,by omega⟩ ∧ ctx.qH g q ≤ code.L + 2 * code.R :=
  qak lay (List.finRange code.C) (by simp) x g hg
lemma Qg.QP {x : G → Fin n} {g : G} (hg : lay.QQ x g ≠ x g) :
    ∃ q : G,x q ≠ ⟨0,by omega⟩ ∧ ctx.qH g q ≤ code.L + 2 * code.R :=
  qak lay (List.finRange code.C).reverse (by simp) x g hg
lemma Qg.VA {x : G → Fin n} {w : G} (hw : code.jE (lay.E x) w) :
    ∃ q ∈ ctx.qD w code.r,x q ≠ ⟨0,by omega⟩:=by
  have hr_lt:=vv code
  apply code.jO x (lay.E x) w _ hw
  refine le_trans (Finset.card_le_card fun g hg => ?_) (lay.Q1 x w)
  simp only [Finset.mem_filter,decide_eq_true_eq,ctx.qO] at hg ⊢
  exact ⟨by omega,Ne.symm hg.2⟩
lemma Qg.Vj {x : G → Fin n} {w : G} (hw : code.jE (lay.QQ x) w) :
    ∃ q ∈ ctx.qD w code.r,x q ≠ ⟨0,by omega⟩:=by
  have hr_lt:=vv code
  apply code.jO x (lay.QQ x) w _ hw
  refine le_trans (Finset.card_le_card fun g hg => ?_) (lay.QJ x w)
  simp only [Finset.mem_filter,decide_eq_true_eq,ctx.qO] at hg ⊢
  exact ⟨by omega,Ne.symm hg.2⟩
lemma Qg.VV {x : G → Fin n} {v w : G}
    (hv : code.qA x v) (hw : w ∈ ctx.qD v (5 * code.R))
    (hs : code.jE (lay.E x) w) : w = v:=by
  apply code.vZ x (lay.E x) v w hv _ hw hs
  refine le_trans (Finset.card_le_card fun g hg => ?_) (lay.Q1 x v)
  simp only [Finset.mem_filter,decide_eq_true_eq] at hg ⊢
  exact ⟨hg.1,Ne.symm hg.2⟩
lemma Qg.VI {x : G → Fin n} {v w : G}
    (hv : code.qA x v) (hw : w ∈ ctx.qD v (5 * code.R))
    (hs : code.jE (lay.QQ x) w) : w = v:=by
  apply code.vZ x (lay.QQ x) v w hv _ hw hs
  refine le_trans (Finset.card_le_card fun g hg => ?_) (lay.QJ x v)
  simp only [Finset.mem_filter,decide_eq_true_eq] at hg ⊢
  exact ⟨hg.1,Ne.symm hg.2⟩
lemma Qg.QC {x : G → Fin n} {g : G} (hg : lay.P x g ≠ x g) :
    ∃ v w : G,Qo code x v w ∧ (g ∈ ctx.qD v code.R ∨ g ∈ ctx.qD w code.R):=by
  by_contra hno
  exact hg (lay.Qu x g (fun v w hs hm => hno ⟨v,w,hs,hm⟩))
lemma Qg.VQ {x : G → Fin n} {v w : G}
    (hpass : jN code x v w)
    (hext : qU code x v w)
    (hnc : ∀ v' w' : G,v' ≠ v → jN code x v' w' → ¬ jF code v w v' w')
    (hempty22 : ∀ g ∈ ctx.qD w (22 * code.R),x g = ⟨0,by omega⟩) :
    (∀ g : G,(g ∈ ctx.qD v code.R ∨ g ∈ ctx.qD w code.R) →
      lay.P x g = qQ code x v w g) ∧
    (∀ g : G,¬ (g ∈ ctx.qD v code.R ∨ g ∈ ctx.qD w code.R) →
      (ctx.qH g v ≤ 9 * code.D ∨ ctx.qH g w ≤ 9 * code.D) → lay.P x g = x g):=by
  have hsur : Qo code x v w :=
    ⟨hpass,Or.inl hext,hnc,
      qaR code hext (vi code hpass) hempty22⟩
  refine ⟨lay.Qq x v w hsur,fun g hnot hnear => ?_⟩
  apply lay.Qu x g
  intro v' w' hsur' hmem'
  by_cases heq : v' = v
  · subst heq
    have hw':=vC code hsur'.1 hpass
    subst hw'
    exact hnot hmem'
  · have hc:=hnc v' w' heq hsur'.1
    simp only [jF,not_or,not_le] at hc
    simp only [ctx.qO] at hmem'
    have hR_lt:=qaJ code
    rcases hnear with hn₁ | hn₂ <;> rcases hmem' with hm₁ | hm₂
    · have:=ctx.qJ v g v';rw [ctx.qK v g,ctx.qK v' g] at *;omega
    · have:=ctx.qJ v g w';rw [ctx.qK v g,ctx.qK w' g] at *;omega
    · have:=ctx.qJ w g v';rw [ctx.qK w g,ctx.qK v' g] at *;omega
    · have:=ctx.qJ w g w';rw [ctx.qK w g,ctx.qK w' g] at *;omega
lemma Qg.VL {x : G → Fin n} {v w : G}
    (hpass : jN code x v w)
    (hcon : qZ code x v w)
    (hnc : ∀ v' w' : G,v' ≠ v → jN code x v' w' → ¬ jF code v w v' w')
    (hempty22 : ∀ g ∈ ctx.qD w (22 * code.R),g ∉ ctx.qD w code.R → x g = ⟨0,by omega⟩) :
    (∀ g : G,(g ∈ ctx.qD v code.R ∨ g ∈ ctx.qD w code.R) →
      lay.P x g = qQ code x v w g) ∧
    (∀ g : G,¬ (g ∈ ctx.qD v code.R ∨ g ∈ ctx.qD w code.R) →
      (ctx.qH g v ≤ 9 * code.D ∨ ctx.qH g w ≤ 9 * code.D) → lay.P x g = x g):=by
  have hsur : Qo code x v w :=
    ⟨hpass,Or.inr hcon,hnc,
      qaN code hcon (vi code hpass) hempty22⟩
  refine ⟨lay.Qq x v w hsur,fun g hnot hnear => ?_⟩
  apply lay.Qu x g
  intro v' w' hsur' hmem'
  by_cases heq : v' = v
  · subst heq
    have hw':=vC code hsur'.1 hpass
    subst hw'
    exact hnot hmem'
  · have hc:=hnc v' w' heq hsur'.1
    simp only [jF,not_or,not_le] at hc
    simp only [ctx.qO] at hmem'
    have hR_lt:=qaJ code
    rcases hnear with hn₁ | hn₂ <;> rcases hmem' with hm₁ | hm₂
    · have:=ctx.qJ v g v';rw [ctx.qK v g,ctx.qK v' g] at *;omega
    · have:=ctx.qJ v g w';rw [ctx.qK v g,ctx.qK w' g] at *;omega
    · have:=ctx.qJ w g v';rw [ctx.qK w g,ctx.qK v' g] at *;omega
    · have:=ctx.qJ w g w';rw [ctx.qK w g,ctx.qK w' g] at *;omega
lemma Qg.VC {x : G → Fin n} {w : G}
    (hnew : code.jE (lay.P x) w) (hold : ¬ code.jE x w) :
    ∃ v : G,
      jN code x v w ∧
      code.jE x v ∧
      ctx.qH v w ≤ code.D ∧
      qU code x v w ∧
      (∀ v' w' : G,v' ≠ v → jN code x v' w' → ¬ jF code v w v' w'):=by
  have hdiff : ∃ g ∈ ctx.qD w code.r,lay.P x g ≠ x g:=by
    by_contra hno
    push Not at hno
    exact hold ((code.qaO (lay.P x) x w hno).1 hnew)
  obtain ⟨g,hg_r,hg_ne⟩:=hdiff
  have hex : ∃ v w₀ : G,Qo code x v w₀ ∧
      (g ∈ ctx.qD v code.R ∨ g ∈ ctx.qD w₀ code.R):=by
    by_contra hno;exact hg_ne (lay.Qu x g (fun v w₀ hs hm => hno ⟨v,w₀,hs,hm⟩))
  obtain ⟨v,w₀,hs,hg_vw⟩:=hex
  have hr_lt:=vv code
  have hR_lt:=qaJ code
  have hagree : ∀ h ∈ ctx.qD w code.r,lay.P x h = qQ code x v w₀ h:=by
    intro h hh_r
    have hnear : h ∈ ctx.qD v (2 * code.D) ∨ h ∈ ctx.qD w₀ (2 * code.D):=by
      rw [ctx.qO] at hh_r hg_r
      simp only [ctx.qO] at hg_vw ⊢
      rcases hg_vw with hgv | hgw₀
      · left
        have h1:=ctx.qJ v g w
        have h2:=ctx.qJ v w h
        rw [ctx.qK g w] at h1
        omega
      · right
        have h1:=ctx.qJ w₀ g w
        have h2:=ctx.qJ w₀ w h
        rw [ctx.qK g w] at h1
        omega
    by_cases hmem : h ∈ ctx.qD v code.R ∨ h ∈ ctx.qD w₀ code.R
    · exact lay.Qq x v w₀ hs h hmem
    · have hP : lay.P x h = x h:=by
        apply lay.Qu x h
        intro v' w' hsur' hmem'
        by_cases heq : v' = v
        · subst heq
          have hw' : w' = w₀:=vC code hsur'.1 hs.1
          subst hw'
          exact hmem hmem'
        · have hnc:=hs.2.2.1 v' w' heq hsur'.1
          simp only [jF,not_or,not_le] at hnc
          simp only [ctx.qO] at hnear hmem'
          rcases hnear with hn₁ | hn₂ <;> rcases hmem' with hm₁ | hm₂
          · have:=ctx.qJ v h v';rw [ctx.qK h v'] at this;omega
          · have:=ctx.qJ v h w';rw [ctx.qK h w'] at this;omega
          · have:=ctx.qJ w₀ h v';rw [ctx.qK h v'] at this;omega
          · have:=ctx.qJ w₀ h w';rw [ctx.qK h w'] at this;omega
      have hM : qQ code x v w₀ h = x h:=by
        classical
        simp only [qQ]
        push Not at hmem
        split_ifs with he hc
        · rw [code.jP _ _ _ _ hmem.2,
            code.jt _ _ _ _ hmem.1]
        · rw [code.jU _ _ _ hmem.2,
            code.jt _ _ _ _ hmem.1]
        · rfl
      rw [hP,hM]
  have hseed_m : code.jE (qQ code x v w₀) w :=
    (code.qaO (lay.P x) (qQ code x v w₀) w hagree).1 hnew
  rcases hs.2.1 with hext | hcon
  · have hm : qQ code x v w₀ =
        code.qX (code.qT x v ((code.qB x v).jR (v⁻¹ * w₀)))
          w₀ (w₀⁻¹ * v):=by
      simp [qQ,hext]
    rw [hm] at hseed_m
    have hdist_vw:=vi code hs.1
    have hvalid_bd : ((code.qB x v).jR (v⁻¹ * w₀)).Valid ctx code.D code.L :=
      (code.jn x v hext.1).jR (by rwa [ctx.jT])
    have hempty_w₀ : ∀ u ∈ ctx.qD w₀ (20 * code.R),
        code.qT x v ((code.qB x v).jR (v⁻¹ * w₀)) u = ⟨0,by omega⟩:=by
      intro u hu
      have hout : u ∉ ctx.qD v code.R:=by
        rw [ctx.qO] at hu ⊢
        have:=ctx.qJ v u w₀
        rw [ctx.qK u w₀] at this
        omega
      rw [code.jt _ _ _ _ hout]
      exact hext.2.2.2.2 u hu
    have hor:=code.qaH _ w₀ (w₀⁻¹ * v) w hempty_w₀
      (by rw [ctx.jT,ctx.qK];exact hdist_vw.1)
      (by rw [ctx.jT,ctx.qK];exact hdist_vw.2) hseed_m
    rcases hor with rfl | hseed_w
    · exact ⟨v,hs.1,code.jS x v hext.1,hdist_vw.2,hext,hs.2.2.1⟩
    · have:=(code.vh x v _ w hext.1 hvalid_bd).1 hseed_w
      exact absurd this hold
  · have hne_ext : ¬ qU code x v w₀ :=
      fun he => jV code he hcon
    have hm : qQ code x v w₀ =
        code.jG (code.qT x v ((code.qB x v).jI)) w₀:=by
      simp [qQ,hne_ext,hcon]
    rw [hm] at hseed_m
    have hvalid_bd : ((code.qB x v).jI).Valid ctx code.D code.L :=
      (code.jn x v hcon.1).jI
    have h1:=code.qaU _ w₀ w hseed_m
    have h2:=(code.vh x v _ w hcon.1 hvalid_bd).1 h1
    exact absurd h2 hold
end DerivedLayer
end OMA.MO364509.V9
namespace OMA.MO364509.Qab
open Finset Function OMA.S_mo_364509 OMA.MO364509.V9
private abbrev iS:=@Function.iterate_succ_apply
private abbrev iS':=@Function.iterate_succ_apply'
private abbrev iA:=@Function.iterate_add_apply
private lemma lT {a b c:ℕ} (h1:a ≤ b) (h2:b ≤ c):a ≤ c:=le_trans h1 h2
private lemma mL {b c:ℕ} (a:ℕ) (h:b ≤ c):a * b ≤ a * c:=Nat.mul_le_mul_left a h
private lemma mR {a b:ℕ} (c:ℕ) (h:a ≤ b):a * c ≤ b * c:=Nat.mul_le_mul_right c h
private lemma aL {b c:ℕ} (h:b ≤ c) (a:ℕ):a + b ≤ a + c:=Nat.add_le_add_left h a
private abbrev VG {G A:Type*} [Group G] [TopologicalSpace A]:Prop :=
 ∃ f:(G->A)->(G->A),Continuous f ∧ (∀ g x,f (shift g x) = shift g (f x)) ∧ IsTopologicallyMixing f
private lemma qdX {G A:Type*} [TopologicalSpace A] [DiscreteTopology A] (I:Finset G)
  (u:G->A):IsOpen {x:G->A | ∀ i ∈ I,x i = u i}:=by
 have:{x:G->A | ∀ i ∈ I,x i = u i} = ⋂ i ∈ I,(fun x:G->A=>x i) ⁻¹' {u i}:=by ext;simp
 rw [this];exact isOpen_biInter_finset fun _ _=>(isOpen_discrete _).preimage (continuous_apply _)
private lemma qdY {G A:Type*} [TopologicalSpace A] [DiscreteTopology A] (U:Set (G->A))
  (hU:IsOpen U) (u:G->A) (hu:u ∈ U):∃ I:Finset G,∀ x,(∀ i ∈ I,x i = u i)->x ∈ U:=by
 obtain ⟨I,w,h1,h2⟩:=isOpen_pi_iff.1 hU u hu
 exact ⟨I,fun _ hx=>h2 fun i hi=>by rw [hx i hi];exact (h1 i hi).2⟩
private lemma qcF {G A:Type*} [TopologicalSpace A] [DiscreteTopology A] (f:(G->A)->(G->A)) :
   IsTopologicallyMixing f ↔ ∀ (I:Finset G) (u v:G->A),∃ N,∀ n,N ≤ n->∃ x,(∀ i ∈ I,x i = u i) ∧ ∀ i ∈ I,(f^[n]) x i = v i:=by
 classical
 refine ⟨fun h I u v=>?_,fun h U V hU hV ⟨u,hu⟩ ⟨v,hv⟩=>?_⟩
 · obtain ⟨N,hN⟩:=h _ _ (qdX I u) (qdX I v) ⟨u,fun _ _=>rfl⟩ ⟨v,fun _ _=>rfl⟩
   exact ⟨N,fun n hn=>by obtain ⟨x,h1,h2⟩:=hN n hn;exact ⟨x,h1,h2⟩⟩
 · obtain ⟨I,hI⟩:=qdY U hU u hu;obtain ⟨J,hJ⟩:=qdY V hV v hv
   obtain ⟨N,hN⟩:=h (I ∪ J) u v
   exact ⟨N,fun n hn=>by
    obtain ⟨x,h1,h2⟩:=hN n hn
    exact ⟨x,hI x fun _ hi=>h1 _ (mem_union_left _ hi),hJ _ fun _ hi=>h2 _ (mem_union_right _ hi)⟩⟩
private lemma qey {G A B:Type*} [Group G] [TopologicalSpace A] [DiscreteTopology A]
  [TopologicalSpace B] [DiscreteTopology B] (e:A ≃ B) (h:VG (G:=G) (A:=A)) :
  VG (G:=G) (A:=B):=by
 obtain ⟨f,h1,h2,h3⟩:=h;rw [qcF] at h3
 let F:(G->B)->(G->B):=fun x g=>e (f (fun k=>e.symm (x k)) g)
 have it:∀ n x,F^[n] x = fun g=>e (f^[n] (fun k=>e.symm (x k)) g):=fun n =>
  Nat.rec (fun _=>funext fun _=>by simp)
   (fun _ ih _=>by rw [iS,ih];funext _;simp [F,iS]) n
 refine ⟨F,continuous_pi fun g=>continuous_of_discreteTopology.comp
   ((continuous_apply g).comp (h1.comp (continuous_pi fun k =>
    continuous_of_discreteTopology.comp (continuous_apply k)))),fun g x=>funext fun k=>congrArg (fun t=>e (t k)) (h2 g fun j=>e.symm (x j)),?_⟩
 rw [qcF];intro I u v
 obtain ⟨N,hN⟩:=h3 I (fun k=>e.symm (u k)) (fun k=>e.symm (v k))
 exact ⟨N,fun n hn=>by
  obtain ⟨x,hx,hy⟩:=hN n hn
  exact ⟨fun k=>e (x k),fun _ hi=>by simp [hx _ hi],fun _ hi=>by rw [it];simp [hy _ hi]⟩⟩
private lemma qdV {H G A:Type*} [Group H] [Group G] [TopologicalSpace A] [DiscreteTopology A]
   (φ:H →* G) (hφ:Injective φ) (h:VG (G:=H) (A:=A)):VG (G:=G) (A:=A):=by
 classical
 obtain ⟨f,h1,h2,h3⟩:=h;rw [qcF] at h3
 let R:G->(G->A)->(H->A):=fun g x k=>x (g * φ k)
 let F:(G->A)->(G->A):=fun x g=>f (R g x) 1
 have hR:∀ g x,R g (F x) = f (R g x):=fun g x=>funext fun k=>by
   change f (R (g * φ k) x) 1 = f (R g x) k
   rw [show R (g * φ k) x = shift k⁻¹ (R g x) from funext fun _=>by simp [R,shift,mul_assoc],h2];simp [shift]
 have it:∀ n g x,R g (F^[n] x) = f^[n] (R g x):=fun n =>
   Nat.rec (fun _ _=>rfl) (fun _ ih _ _=>by rw [iS,ih,hR,iS]) n
 refine ⟨F,continuous_pi fun _=>(continuous_apply 1).comp (h1.comp (continuous_pi fun _=>continuous_apply _)),fun a x=>funext fun g=>by
     change f (R g (shift a x)) 1 = f (R (a⁻¹ * g) x) 1
     rw [show R g (shift a x) = R (a⁻¹ * g) x from funext fun _=>by simp [R,shift,mul_assoc]],?_⟩
 rw [qcF];intro I u v
 let rep:G->G:=fun g=>(QuotientGroup.mk g:G ⧸ φ.range).out
 have hrep:∀ g,∃ k,g = rep g * φ k:=fun g=>by
   obtain ⟨k,hk⟩:(rep g)⁻¹ * g ∈ φ.range:=by rw [<- QuotientGroup.eq];exact Quotient.out_eq _
   exact ⟨k,by rw [hk];group⟩
 choose κ hκ using hrep
 have hrr:∀ g k,rep (rep g * φ k) = rep g:=fun g k=>by
   have:(QuotientGroup.mk (rep g * φ k):G ⧸ φ.range) = QuotientGroup.mk g:=by
     rw [eq_comm,QuotientGroup.eq];exact ⟨(κ g)⁻¹ * k,by nth_rewrite 2 [hκ g];rw [map_mul,map_inv];group⟩
   simp only [rep,this]
 have hκκ:∀ g k,κ (rep g * φ k) = k:=fun g k=>by
   have:=hκ (rep g * φ k);rw [hrr] at this;exact (hφ (mul_left_cancel this)).symm
 let I':=I.image κ;choose N hN using fun g:G=>h3 I' (R (rep g) u) (R (rep g) v)
 refine ⟨I.sup N,fun n hn=>?_⟩
 have hc:∀ g,∃ y:H->A,g ∈ I.image rep->(∀ i ∈ I',y i = R g u i) ∧ ∀ i ∈ I',f^[n] y i = R g v i:=fun g=>by
   by_cases hg:g ∈ I.image rep
   · obtain ⟨i,hi,rfl⟩:=mem_image.1 hg
     obtain ⟨y,hy⟩:=hN i n (le_trans (le_sup hi) hn);exact ⟨y,fun _=>hy⟩
   · exact ⟨R g u,fun h=>absurd h hg⟩
 choose y hy using hc
 let x:G->A:=fun g=>y (rep g) (κ g)
 have hx:∀ g,R (rep g) x = y (rep g):=fun g=>funext fun k=>by
   change y (rep (rep g * φ k)) (κ (rep g * φ k)) = _;rw [hrr,hκκ]
 refine ⟨x,fun i hi=>?_,fun i hi=>?_⟩
 · have:=(hy (rep i) (mem_image_of_mem _ hi)).1 (κ i) (mem_image_of_mem _ hi)
   change y (rep i) (κ i) = u i;rw [this];change u (rep i * φ (κ i)) = u i;rw [<- hκ i]
 · have:=(hy (rep i) (mem_image_of_mem _ hi)).2 (κ i) (mem_image_of_mem _ hi)
   rw [<- hx,<- it] at this;change F^[n] x (rep i * φ (κ i)) = v (rep i * φ (κ i)) at this;rwa [<- hκ i] at this
private lemma qeZ {A:Type*} [TopologicalSpace A] [DiscreteTopology A] :
  VG (G:=Multiplicative ℤ) (A:=A):=by
 classical
 let c:Multiplicative ℤ:=Multiplicative.ofAdd 1
 let F:(Multiplicative ℤ->A)->(Multiplicative ℤ->A):=fun x k=>x (k * c)
 have it:∀ n x k,F^[n] x k = x (k * c ^ n):=fun n =>
  Nat.rec (fun _ _=>by simp) (fun _ ih _ _=>by rw [iS,ih];simp [F,pow_succ,mul_assoc]) n
 refine ⟨F,continuous_pi fun _=>continuous_apply _,fun _ _=>funext fun _=>by simp [F,shift,mul_assoc],?_⟩
 rw [qcF];intro I u v
 refine ⟨2 * (I.sup fun i=>(Multiplicative.toAdd i).natAbs) + 1,fun n hn=>?_⟩
 have hd:∀ i ∈ I,i * c ^ n ∉ I:=fun i hi hj=>by
  have:=le_sup (f:=fun i=>(Multiplicative.toAdd i).natAbs) hi
  have hb:=le_sup (f:=fun i=>(Multiplicative.toAdd i).natAbs) hj
  rw [show Multiplicative.toAdd (i * c ^ n) = Multiplicative.toAdd i + n by simp [c]] at hb;omega
 exact ⟨fun k=>if k ∈ I then u k else v (k * (c ^ n)⁻¹),fun _ hi=>if_pos hi,fun _ hi=>by rw [it,if_neg (hd _ hi)];simp⟩
private lemma qe7 {G A:Type*} [Group G] [TopologicalSpace A] [DiscreteTopology A]
  [Finite A] [Nontrivial A] (h:VG (G:=G) (A:=A)) :
  ∃ S:Finset G,Infinite (Subgroup.closure (S:Set G)):=by
 classical
 obtain ⟨f,h1,h2,h3⟩:=h;rw [qcF] at h3
 obtain ⟨S,hS⟩:∃ S:Finset G,∀ x y:G->A,(∀ i ∈ S,x i = y i)->f x 1 = f y 1:=by
  choose I hI using fun x:G->A=>qdY ((fun z:G->A=>f z 1) ⁻¹' {f x 1})
   ((isOpen_discrete _).preimage ((continuous_apply 1).comp h1)) x rfl
  obtain ⟨t,ht⟩:=isCompact_univ.elim_finite_subcover
   (fun x:G->A=>{y:G->A | ∀ i ∈ I x,y i = x i}) (fun _=>qdX _ _)
   fun x _=>Set.mem_iUnion.2 ⟨x,fun _ _=>rfl⟩
  refine ⟨t.biUnion I,fun x y hxy=>?_⟩
  obtain ⟨z,hz,hx⟩:=Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  exact (hI z x hx).trans (hI z y fun i hi=>by rw [<- hxy i (mem_biUnion.2 ⟨z,hz,hi⟩)];exact hx i hi).symm
 refine ⟨S,?_⟩;by_contra hinf;rw [not_infinite_iff_finite] at hinf
 let H:=Subgroup.closure (S:Set G)
 have step:∀ x y:G->A,(∀ i ∈ H,x i = y i)->∀ i ∈ H,f x i = f y i:=fun x y hxy i hi=>by
  have e:∀ z:G->A,f z i = f (shift i⁻¹ z) 1:=fun _=>by rw [h2];simp [shift]
  rw [e,e];exact hS _ _ fun _ hj=>by simp only [shift,inv_inv];exact hxy _ (H.mul_mem hi (Subgroup.subset_closure hj))
 have it:∀ n x y,(∀ i ∈ H,x i = y i)->∀ i ∈ H,f^[n] x i = f^[n] y i:=fun n =>
  Nat.rec (fun _ _ h=>h) (fun _ ih _ _ h=>by rw [iS,iS];exact ih _ _ (step _ _ h)) n
 obtain ⟨a,b,hab⟩:=exists_pair_ne A;have hf:(H:Set G).Finite:=Set.toFinite _
 obtain ⟨N,hN⟩:=h3 hf.toFinset (fun _=>a) (fun _=>a)
 obtain ⟨M,hM⟩:=h3 hf.toFinset (fun _=>a) (fun _=>b)
 obtain ⟨x,x1,x2⟩:=hN (max N M) (le_max_left _ _);obtain ⟨y,y1,y2⟩:=hM (max N M) (le_max_right _ _)
 have:=it (max N M) x y (fun i hi=>by rw [x1 i (hf.mem_toFinset.2 hi),y1 i (hf.mem_toFinset.2 hi)]) 1 H.one_mem
 rw [x2 1 (hf.mem_toFinset.2 H.one_mem),y2 1 (hf.mem_toFinset.2 H.one_mem)] at this;exact hab this
theorem qcL
   (hcore:∀ (n:ℕ),2 ≤ n->∀ (G:Type) [Group G],Group.FG G->Infinite G->(∀ g:G,IsOfFinOrder g)->∃ f:(G->Fin n)->(G->Fin n),Continuous f ∧
     (∀ (g:G) (x:G->Fin n),f (shift g x) = shift g (f x)) ∧ IsTopologicallyMixing f) :
   ∀ (G A:Type*) [Group G] [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Nontrivial A],(∃ f:(G->A)->(G->A),Continuous f ∧
     (∀ (g:G) (x:G->A),f (shift g x) = shift g (f x)) ∧ IsTopologicallyMixing f) ↔ ∃ S:Finset G,Infinite (Subgroup.closure (S:Set G)):=by
 intro G A _ _ _ _ _;refine ⟨qe7,fun ⟨S,hS⟩=>?_⟩
 let K:=Subgroup.closure (S:Set G)
 have:Group.FG K:=(Group.fg_iff_subgroup_fg K).2 ⟨S,rfl⟩
 refine qdV K.subtype K.subtype_injective ?_
 by_cases ht:∀ g:K,IsOfFinOrder g
 · have:Countable K:=by
    have hr:(FreeGroup.lift fun s:(S:Set G)=>(s:G)).range = K:=by
     rw [FreeGroup.range_lift_eq_closure,Subtype.range_coe]
    rw [<- hr]
    have:Countable (FreeGroup (S:Set G)):=Surjective.countable (f:=FreeGroup.mk)
     fun x=>by induction x using Quot.inductionOn with | h l=>exact ⟨l,rfl⟩
    exact (MonoidHom.rangeRestrict_surjective _).countable
   let e:Shrink.{0} K ≃* K:=Shrink.mulEquiv
   exact qdV e.toMonoidHom e.injective (qey (Finite.equivFin A).symm
    (hcore _ Finite.one_lt_card _ (Group.fg_of_surjective (f:=e.symm.toMonoidHom) e.symm.surjective)
     (Infinite.of_injective e.symm e.symm.injective) fun x=>by simpa using e.symm.toMonoidHom.isOfFinOrder (ht (e x))))
 · rw [not_forall] at ht;obtain ⟨c,hc⟩:=ht
   exact qdV (zpowersHom K c) (fun _ _ hab =>
    Multiplicative.toAdd.injective (injective_zpow_iff_not_isOfFinOrder.2 hc hab)) qeZ
private lemma qdd {G:Type*} [Group G] (l:List G):(l.reverse.map (·⁻¹)).prod = l.prod⁻¹:=by
 induction l with | nil=>simp | cons _ _ ih=>rw [List.reverse_cons,List.map_append,List.prod_append,ih];simp [mul_inv_rev]
private lemma qcx {a b:ℕ} (h:a ≤ 2 ^ b):Nat.log 2 a ≤ b:=by
 have:=Nat.log_mono_right (b:=2) h;rwa [Nat.log_pow (by decide:1 < 2)] at this
private lemma qew {k n:ℕ} (hk:1 ≤ k) (hn:2 * k ≤ n):k * (n + 1) < 2 ^ n:=by
 have hb:k * (2 * k + 1) < 2 ^ (2 * k):=by
   clear hn;induction k with
   | zero=>omega
   | succ k ih =>
     rcases k with _ | k
     · decide
     · have:=ih (by omega)
       have:2 ^ (2 * (k + 2)) = 4 * 2 ^ (2 * (k + 1)):=by
        rw [show 2 * (k + 2) = 2 * (k + 1) + 2 by ring,pow_add];ring
       nlinarith
 obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hn;clear hn
 induction d with
 | zero=>simpa using hb
 | succ d ih=>rw [show 2 * k + (d + 1) = (2 * k + d) + 1 by ring,pow_succ];nlinarith
private structure Bus {G:Type} (dS:G->G->ℕ) (w:ℤ->G) where
 bh:G->ℤ
 ray:G->ℕ->G
 lip:∀ u v,(bh u - bh v).natAbs ≤ dS u v
 onw:∀ j,bh (w j) = j
 r0:∀ v,ray v 0 = v
 rst:∀ v k,dS (ray v k) (ray v (k + 1)) = 1
 rbh:∀ v k,bh (ray v k) = bh v + k
 rmg:∀ v,∃ k0:ℕ,∃ j0:ℤ,∀ k,k0 ≤ k->ray v k = w (j0 + (k - k0:ℕ))
private noncomputable def mkB {G:Type} (dS:G->G->ℕ)
   (hd0:∀ u,dS u u = 0) (hd_eq0:∀ u v,dS u v = 0 ↔ u = v)
   (hd_c:∀ u v,dS u v = dS v u) (hd_t:∀ u v w,dS u w ≤ dS u v + dS v w)
   (hd_s:∀ u v k,dS u v = k + 1->∃ w,dS u w = k ∧ dS w v = 1)
   (w:ℤ->G) (hw:∀ i j:ℤ,dS (w i) (w j) = (i - j).natAbs):Bus dS w:=by
 let φ:G->ℕ->ℤ:=fun v j=>(j:ℤ) - (dS v (w j):ℤ)
 have hm1:∀ v j,φ v j ≤ φ v (j + 1):=fun v j=>by
   have h1:=hd_t v (w (j:ℤ)) (w ((j + 1:ℕ):ℤ))
   have h2:dS (w (j:ℤ)) (w ((j + 1:ℕ):ℤ)) = 1:=by rw [hw];omega
   dsimp [φ];push_cast at h1 h2 ⊢;omega
 have hmo:∀ v {i j},i ≤ j->φ v i ≤ φ v j:=fun v {i _} h=>by
   obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le h
   exact Nat.rec le_rfl (fun d ih=>le_trans ih (hm1 v (i + d))) d
 have hbd:∀ v j,φ v j ≤ (dS (w 0) v:ℤ):=fun v j=>by
   have:=hd_t (w 0) v (w j);have:dS (w 0) (w j) = j:=by rw [hw];omega
   dsimp [φ];omega
 have hst:∀ v,∃ J,∀ j,J ≤ j->φ v j = φ v J:=fun v=>by
   let Tset:Set ℕ:=Set.range fun j:ℕ=>((dS (w 0) v:ℤ) - φ v j).toNat
   obtain ⟨J,hJ⟩:=Nat.sInf_mem (s:=Tset) ⟨_,0,rfl⟩
   exact ⟨J,fun j hj=>by
     have:=hmo v hj;have:=hbd v j;have:=hbd v J
     have:=Nat.sInf_le (s:=Tset) ⟨j,rfl⟩;rw [<- hJ] at this;dsimp at this;omega⟩
 choose Jf hJf using hst
 let bh:G->ℤ:=fun v=>φ v (Jf v)
 have hlip:∀ u v,(bh u - bh v).natAbs ≤ dS u v:=fun u v=>by
   let j:=max (Jf u) (Jf v)
   have hu:=hJf u j (le_max_left _ _);have hv:=hJf v j (le_max_right _ _)
   have:=hd_t u v (w j);have h2:=hd_t v u (w j);rw [hd_c v u] at h2
   dsimp [bh,φ] at hu hv ⊢;omega
 have hbw:∀ k,bh (w k) = k:=fun k=>by
   let j:=max (Jf (w k)) k.natAbs
   have hj:=hJf (w k) j (le_max_left _ _);have:=le_max_right (Jf (w k)) k.natAbs
   dsimp [bh,φ] at hj ⊢;rw [hw k j] at hj;omega
 have ex_p:∀ d u v,dS u v = d->∃ p:ℕ->G,p 0 = u ∧ p d = v ∧ ∀ k < d,dS (p k) (p (k + 1)) = 1 :=
   fun d=>by
     induction d with
     | zero=>intro u v h;have he:=(hd_eq0 u v).1 h;subst he;exact ⟨fun _=>u,rfl,rfl,fun _ hk=>absurd hk (Nat.not_lt_zero _)⟩
     | succ d ih =>
       intro u v h;obtain ⟨_,hm,hmv⟩:=hd_s u v d h;obtain ⟨p0,hp0,hpd,hps⟩:=ih u _ hm
       exact ⟨fun k=>if k ≤ d then p0 k else v,by simp [hp0],by simp,fun k hk=>by
        dsimp;rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hkd | rfl
        · rw [if_pos hkd.le,if_pos (by omega:k + 1 ≤ d)];exact hps k hkd
        · rw [if_pos le_rfl,if_neg (by omega),hpd];exact hmv⟩
 choose pf hpf0 hpfm hpfs using fun v:G=>ex_p (dS v (w (Jf v))) v (w (Jf v)) rfl
 let mf:G->ℕ:=fun v=>dS v (w (Jf v))
 let ray:G->ℕ->G:=fun v k=>if k ≤ mf v then pf v k else w ((Jf v:ℤ) + (k - mf v:ℕ))
 refine ⟨bh,ray,hlip,hbw,fun v=>by simp [ray,hpf0],fun v k=>?_,fun v k=>?_,fun v=>⟨mf v,(Jf v:ℤ),fun k hk=>by
     dsimp [ray];by_cases he:k = mf v
     · subst he;rw [if_pos le_rfl,Nat.sub_self];simpa using hpfm v
     · rw [if_neg (by omega)]⟩⟩
 · dsimp [ray];rcases lt_trichotomy k (mf v) with hlt | rfl | hgt
   · rw [if_pos hlt.le,if_pos (by omega:k + 1 ≤ mf v)];exact hpfs v k hlt
   · rw [if_pos le_rfl,if_neg (by omega),show pf v (mf v) = w (Jf v) from hpfm v,hw];omega
   · rw [if_neg (by omega),if_neg (by omega),hw];omega
 · dsimp [ray];have hJeq:(Jf v:ℤ) = bh v + mf v:=by dsimp [bh,φ,mf];omega
   by_cases hkm:k ≤ mf v
   · have hdp:∀ a d,a + d ≤ mf v->dS (pf v a) (pf v (a + d)) ≤ d:=fun a d =>
       Nat.rec (fun _=>by simp [hd0]) (fun d ih hle=>by
        have:=hd_t (pf v a) (pf v (a + d)) (pf v (a + d + 1))
        have:=hpfs v (a + d) (by dsimp [mf] at hle;omega)
        have:=ih (by omega);rw [show a + (d + 1) = a + d + 1 by ring];omega) d
     rw [if_pos hkm];have:=hlip (pf v k) v
     have:dS (pf v k) v ≤ k:=by rw [hd_c];simpa [hpf0] using hdp 0 k (by omega)
     have h3:=hlip (w (Jf v)) (pf v k)
     have:dS (w (Jf v)) (pf v k) ≤ mf v - k:=by
       have:=hdp k (mf v - k) (by omega)
       rwa [show k + (mf v - k) = mf v by omega,show pf v (mf v) = w (Jf v) from hpfm v,hd_c] at this
     rw [hbw] at h3;omega
   · rw [if_neg hkm,hbw];omega
noncomputable def qdG (G:Type) [Group G] (hfg:Group.FG G) [Infinite G] :
  Qa G:=by
 classical
 have hT:∃ T:Finset G,Subgroup.closure (T:Set G) = ⊤:=Group.fg_def.1 hfg
 let T:=hT.choose;let S:=(T ∪ T.image (·⁻¹)).erase 1
 have h1S:(1:G) ∉ S:=notMem_erase 1 _
 have hinvS:∀ {s:G},s ∈ S->s⁻¹ ∈ S:=fun hs=>by
  refine mem_erase.2 ⟨inv_ne_one.2 (mem_erase.1 hs).1,?_⟩
  rcases mem_union.1 (mem_erase.1 hs).2 with h | h
  · exact mem_union_right _ (mem_image_of_mem _ h)
  · obtain ⟨_,ht,rfl⟩:=mem_image.1 h;simpa using mem_union_left (T.image (·⁻¹)) ht
 have hclS:Subgroup.closure (S:Set G) = ⊤:=by
  rw [eq_top_iff,<- hT.choose_spec,Subgroup.closure_le];intro t ht
  by_cases h1:t = 1;· exact h1 ▸ one_mem _
  exact Subgroup.subset_closure (mem_erase.2 ⟨h1,mem_union_left _ ht⟩)
 have hreach:∀ g:G,∃ k,∃ l:List G,(∀ s ∈ l,s ∈ S) ∧ l.length = k ∧ l.prod = g:=fun g =>
  Subgroup.closure_induction (p:=fun x _=>∃ k,∃ l:List G,(∀ s ∈ l,s ∈ S) ∧ l.length = k ∧ l.prod = x)
     (fun x hx=>⟨1,[x],fun _ hs=>by rw [List.mem_singleton] at hs;exact hs ▸ hx,rfl,by simp⟩)
     ⟨0,[],by simp,rfl,rfl⟩
     (fun _ _ _ _ ⟨k1,l1,hl1,hn1,hp1⟩ ⟨k2,l2,hl2,hn2,hp2⟩ =>
        ⟨k1 + k2,l1 ++ l2,fun _ hs=>(List.mem_append.1 hs).elim (hl1 _) (hl2 _),by simp [hn1,hn2],by rw [List.prod_append,hp1,hp2]⟩)
     (fun _ _ ⟨k,l,hl,hn,hp⟩=>⟨k,l.reverse.map (·⁻¹),fun _ hs=>by obtain ⟨t,ht,rfl⟩:=List.mem_map.1 hs;exact hinvS (hl t (List.mem_reverse.1 ht)),by simp [hn],by rw [qdd,hp]⟩)
     (show g ∈ Subgroup.closure (S:Set G) by rw [hclS];trivial)
 let wL:G->ℕ:=fun g=>Nat.find (hreach g)
 have hws:∀ g,∃ l:List G,(∀ s ∈ l,s ∈ S) ∧ l.length = wL g ∧ l.prod = g:=fun g=>Nat.find_spec (hreach g)
 have hwl:∀ {l:List G} {g},(∀ s ∈ l,s ∈ S)->l.prod = g->wL g ≤ l.length :=
  fun hl hp=>Nat.find_min' (hreach _) ⟨_,hl,rfl,hp⟩
 have hw1:wL 1 = 0:=Nat.eq_zero_of_le_zero (hwl (l:=[]) (by simp) rfl)
 have hw0:∀ g,wL g = 0 ↔ g = 1:=fun g =>
  ⟨fun h=>by obtain ⟨l,_,hl,hp⟩:=hws g;rw [h] at hl;rw [List.eq_nil_of_length_eq_zero hl] at hp;exact hp.symm,fun h=>h ▸ hw1⟩
 have hwi:∀ g,wL g⁻¹ = wL g:=by
  have le:∀ g,wL g⁻¹ ≤ wL g:=fun g=>by
     obtain ⟨l,hl,hn,hp⟩:=hws g
     simpa [hn] using hwl (l:=l.reverse.map (·⁻¹))
        (fun _ hs=>by obtain ⟨t,ht,rfl⟩:=List.mem_map.1 hs;exact hinvS (hl t (List.mem_reverse.1 ht)))
        (by rw [qdd,hp])
  exact fun g=>le_antisymm (le g) (by simpa using le g⁻¹)
 have hwm:∀ a b,wL (a * b) ≤ wL a + wL b:=fun a b=>by
  obtain ⟨l1,hl1,hn1,hp1⟩:=hws a;obtain ⟨l2,hl2,hn2,hp2⟩:=hws b
  simpa [hn1,hn2] using hwl (l:=l1 ++ l2) (g:=a * b)
     (fun _ hs=>(List.mem_append.1 hs).elim (hl1 _) (hl2 _)) (by rw [List.prod_append,hp1,hp2])
 have hwS:∀ g,wL g = 1 ↔ g ∈ S:=fun g =>
  ⟨fun h=>by obtain ⟨l,hl,hn,hp⟩:=hws g;obtain ⟨s,rfl⟩:=List.length_eq_one_iff.1 (by rwa [h] at hn);simp only [List.prod_cons,List.prod_nil,mul_one] at hp;exact hp ▸ hl s (by simp),
    fun hg=>by
       have:wL g ≤ 1:=by simpa using hwl (l:=[g]) (g:=g) (by simpa using hg) (by simp)
       have:wL g ≠ 0:=fun h0=>h1S ((hw0 g).1 h0 ▸ hg);omega⟩
 let dS:G->G->ℕ:=fun u v=>wL (u⁻¹ * v)
 have hd0:∀ u,dS u u = 0:=fun _=>by simp [dS,hw1]
 have hd_eq0:∀ u v,dS u v = 0 ↔ u = v:=fun _ _=>by simp only [dS,hw0,inv_mul_eq_one]
 have hd_c:∀ u v,dS u v = dS v u:=fun u v=>by
  change wL (u⁻¹ * v) = wL (v⁻¹ * u);rw [show v⁻¹ * u = (u⁻¹ * v)⁻¹ by group,hwi]
 have hd_t:∀ u v w,dS u w ≤ dS u v + dS v w:=fun u v w=>by
  change wL (u⁻¹ * w) ≤ wL (u⁻¹ * v) + wL (v⁻¹ * w);rw [show u⁻¹ * w = (u⁻¹ * v) * (v⁻¹ * w) by group];exact hwm _ _
 have hd_l:∀ g u v,dS (g * u) (g * v) = dS u v:=fun _ _ _=>by simp only [dS];congr 1;group
 have hd_1:∀ u v,dS u v = 1 ↔ u⁻¹ * v ∈ S:=fun _ _=>hwS _
 have hd_s:∀ u v k,dS u v = k + 1->∃ w,dS u w = k ∧ dS w v = 1:=fun u v k h=>by
  obtain ⟨l,hl,hn,hp⟩:=hws (u⁻¹ * v);have hwl':wL (u⁻¹ * v) = k + 1:=h;rw [hwl'] at hn
  have hne:l ≠ []:=fun h0=>by simp [h0] at hn
  have hsp:=List.dropLast_append_getLast hne
  have hpr:l.dropLast.prod * l.getLast hne = u⁻¹ * v:=by simpa using (congrArg List.prod hsp).trans hp
  let w:=u * l.dropLast.prod
  have:dS u w ≤ k:=by
     change wL (u⁻¹ * w) ≤ k;rw [show u⁻¹ * w = l.dropLast.prod by simp [w]]
     exact le_trans (hwl (g:=l.dropLast.prod) (fun _ hx=>hl _ (hsp ▸ List.mem_append_left _ hx)) rfl) (by simp [hn])
  have hwv:dS w v = 1:=by
     rw [hd_1,show w⁻¹ * v = l.getLast hne by
        calc w⁻¹ * v = l.dropLast.prod⁻¹ * (u⁻¹ * v):=by simp [w];group
         _ = l.dropLast.prod⁻¹ * (l.dropLast.prod * l.getLast hne):=by rw [<- hpr]
         _ = l.getLast hne:=by group]
     exact hl _ (List.getLast_mem hne)
  have:=hd_t u w v;exact ⟨w,by omega,hwv⟩
 let stB:Finset G->Finset G:=fun a=>a ∪ a.biUnion fun g=>S.image (g * ·)
 let b1:ℕ->Finset G:=fun t=>stB^[t] {1}
 have mb1:∀ t g,g ∈ b1 t ↔ wL g ≤ t:=fun t =>
  Nat.rec (fun _=>by simp [b1,hw0]) (fun t ih g=>by
     rw [show b1 (t + 1) = stB (b1 t) from iS' stB t {1}]
     simp only [stB,mem_union,mem_biUnion,mem_image,ih]
     refine ⟨fun h=>?_,fun hle=>?_⟩
     · rcases h with h | ⟨u,hu,s,hs,rfl⟩
       · omega
       · have:=hwm u s;rw [(hwS s).2 hs] at this;omega
     · by_cases ht:wL g ≤ t
       · exact Or.inl ht
       · obtain ⟨u,hu,hus⟩:=hd_s 1 g t (by simp [dS];omega)
         exact Or.inr ⟨u,by simpa [dS] using hu.le,u⁻¹ * g,(hd_1 u g).1 hus,by group⟩) t
 let qD:G->ℕ->Finset G:=fun u t=>(b1 t).image (u * ·)
 have mball:∀ u v t,v ∈ qD u t ↔ dS u v ≤ t:=fun u v t=>by
  simp only [qD,mem_image,mb1,dS]
  exact ⟨fun ⟨_,hg,he⟩=>by simpa [<- he] using hg,fun h=>⟨u⁻¹ * v,h,by group⟩⟩
 have cball:∀ u t,(qD u t).card = (b1 t).card:=fun u _=>card_image_of_injective _ (mul_right_injective u)
 have b_pow:∀ t,(b1 t).card ≤ (S.card + 1) ^ t:=fun t =>
  Nat.rec (by simp [b1]) (fun t ih=>by
     rw [show b1 (t + 1) = stB (b1 t) from iS' stB t {1}]
     have:=card_union_le (b1 t) ((b1 t).biUnion fun u=>S.image (u * ·))
     have:((b1 t).biUnion fun u=>S.image (u * ·)).card ≤ (b1 t).card * S.card :=
        le_trans card_biUnion_le (le_trans (sum_le_sum fun _ _=>card_image_le) (by simp))
     rw [pow_succ];nlinarith) t
 have ex_wl:∀ k,∃ g:G,wL g = k:=fun k=>by
  have:∃ g:G,k ≤ wL g:=by
     by_contra hno;push Not at hno
     exact Set.infinite_univ ((b1 k).finite_toSet.subset fun g _=>(mb1 k g).2 (hno g).le)
  obtain ⟨g,hg⟩:=this
  have hd:∀ d x,wL x = k + d->∃ y:G,wL y = k:=fun d=>Nat.rec
     (fun x hx=>⟨x,by simpa using hx⟩)
     (fun d ih x hx=>by obtain ⟨w,hw,_⟩:=hd_s 1 x (k + d) (by simp [dS];omega);exact ih w (by simpa [dS] using hw)) d
  exact hd (wL g - k) g (by omega)
 have ex_seg:∀ n:ℕ,∃ γ:ℤ->G,γ 0 = 1 ∧ ∀ i j:ℤ,i.natAbs ≤ n->j.natAbs ≤ n->dS (γ i) (γ j) = (i - j).natAbs:=fun n=>by
  obtain ⟨g,hg⟩:=ex_wl (2 * n);obtain ⟨l,hl,hlen,hp⟩:=hws g;rw [hg] at hlen
  have hsd:∀ a b,a ≤ b->b ≤ 2 * n->dS (l.take a).prod (l.take b).prod = b - a:=fun a b hab hb=>by
     have ht:l.take b = l.take a ++ (l.drop a).take (b - a):=by
        conv_lhs=>rw [show b = a + (b - a) by omega,List.take_add]
     have hm:(l.take a).prod⁻¹ * (l.take b).prod = ((l.drop a).take (b - a)).prod:=by
        rw [ht,List.prod_append];group
     have hde:dS (l.take a).prod (l.take b).prod = wL ((l.drop a).take (b - a)).prod:=by
        change wL ((l.take a).prod⁻¹ * (l.take b).prod) = _;rw [hm]
     have hle:dS (l.take a).prod (l.take b).prod ≤ b - a:=by
        rw [hde];exact le_trans (hwl (g:=((l.drop a).take (b - a)).prod)
         (fun _ hs=>hl _ (List.mem_of_mem_drop (List.mem_of_mem_take hs))) rfl) (by simp [hlen])
     have hge:b - a ≤ dS (l.take a).prod (l.take b).prod:=by
        have hge_eq:g = (l.take a).prod * ((l.drop a).take (b - a)).prod * (l.drop b).prod:=by
         conv_lhs=>rw [<- hp,(List.take_append_drop b l).symm,ht]
         simp [List.prod_append,mul_assoc]
        have:=hwl (g:=(l.take a).prod) (fun _ hs=>hl _ (List.mem_of_mem_take hs)) rfl
        have:=hwl (g:=(l.drop b).prod) (fun _ hs=>hl _ (List.mem_of_mem_drop hs)) rfl
        have t1:=hwm ((l.take a).prod * ((l.drop a).take (b - a)).prod) (l.drop b).prod
        have t2:=hwm (l.take a).prod ((l.drop a).take (b - a)).prod
        rw [<- hge_eq,hg] at t1;simp [hlen] at *;omega
     exact le_antisymm hle hge
  let γ:ℤ->G:=fun i=>(l.take n).prod⁻¹ * (l.take ((n:ℤ) + i).toNat).prod
  refine ⟨γ,by simp [γ],fun i j hi hj=>?_⟩
  rw [show dS (γ i) (γ j) = dS (l.take ((n:ℤ) + i).toNat).prod (l.take ((n:ℤ) + j).toNat).prod from hd_l _ _ _]
  by_cases hij:i ≤ j;· rw [hsd _ _ (by omega) (by omega)];omega
  rw [hd_c,hsd _ _ (by omega) (by omega)];omega
 choose seg hseg0 hsegd using ex_seg
 let st:ℕ->{s:Set ℕ // s.Infinite}->(G × G) × {s:Set ℕ // s.Infinite}:=fun k I =>
  let I':Set ℕ:=I.val \ (range k:Set ℕ)
  haveI:Infinite I':=(I.property.sdiff (finite_toSet _)).to_subtype
  let f:I'->{p:G × G // p ∈ b1 k ×ˢ b1 k}:=fun ⟨n,hn⟩ =>
     have:k ≤ n:=by simpa [mem_range] using hn.2
     ⟨(seg n k,seg n (-k)),mem_product.2
        ⟨(mb1 k _).2 (by have:=hsegd n 0 k (by omega) (by omega);rw [hseg0] at this;simpa [dS] using this.le),
         (mb1 k _).2 (by have:=hsegd n 0 (-k) (by omega) (by omega);rw [hseg0] at this;simpa [dS] using this.le)⟩⟩
  have hf:=Finite.exists_infinite_fiber f
  (hf.choose.val,⟨Subtype.val '' (f ⁻¹' {hf.choose}),(Set.infinite_coe_iff.1 hf.choose_spec).image Subtype.val_injective.injOn⟩)
 let seq:ℕ->(G × G) × {s:Set ℕ // s.Infinite} :=
  fun k=>Nat.rec ((1,1),⟨Set.univ,Set.infinite_univ⟩) (fun m a=>st (m + 1) a.2) k
 have hsub:∀ k,(seq (k + 1)).2.val ⊆ (seq k).2.val:=fun _=>by rintro _ ⟨⟨_,hr⟩,_,rfl⟩;exact hr.1
 have hmono:∀ {k1 k2},k1 ≤ k2->(seq k2).2.val ⊆ (seq k1).2.val:=fun {k1 _} h=>by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le h
  exact Nat.rec Set.Subset.rfl (fun d ih=>(hsub (k1 + d)).trans ih) d
 have hval:∀ k n,n ∈ (seq k).2.val->k ≤ n ∧ seg n k = (seq k).1.1 ∧ seg n (-k) = (seq k).1.2:=fun k=>by
  cases k with
  | zero=>intro n _;exact ⟨Nat.zero_le n,hseg0 n,hseg0 n⟩
  | succ _=>rintro _ ⟨⟨_,hr⟩,hfr,rfl⟩;have hq:=congrArg Subtype.val (Set.mem_singleton_iff.1 hfr)
            exact ⟨by simpa [mem_range] using hr.2,congrArg Prod.fst hq,congrArg Prod.snd hq⟩
 let z:ℤ->G:=fun i=>if 0 ≤ i then (seq i.toNat).1.1 else (seq i.natAbs).1.2
 have hz0:z 0 = 1:=by simp [z,seq]
 have hzd:∀ i j:ℤ,dS (z i) (z j) = (i - j).natAbs:=fun i j=>by
  let k:=max i.natAbs j.natAbs;obtain ⟨n,hn⟩:=(seq k).2.property.nonempty
  have hv:∀ t:ℤ,t.natAbs ≤ k->seg n t = z t:=fun t ht=>by
     have h:=hval t.natAbs n (hmono ht hn)
     by_cases hp:0 ≤ t
     · simp only [z,if_pos hp,show t.toNat = t.natAbs by omega]
       exact (congrArg (seg n) (by omega:t = (t.natAbs:ℤ))).trans h.2.1
     · simp only [z,if_neg hp];exact (congrArg (seg n) (by omega:t = -(t.natAbs:ℤ))).trans h.2.2
  have hkn:=(hval k n hn).1
  rw [<- hv i (le_max_left _ _),<- hv j (le_max_right _ _)]
  exact hsegd n i j (le_trans (le_max_left _ _) hkn) (le_trans (le_max_right _ _) hkn)
 have sb:∀ t:ℕ,t + 1 ≤ (b1 t).card:=fun t=>by
  have hinj:Injective fun i:Fin (t + 1)=>z i.val:=fun i j hij=>by
     dsimp at hij;have h:=hzd i.val j.val;rw [hij,hd0] at h;exact Fin.ext (by omega)
  calc t + 1 = (univ.image fun i:Fin (t + 1)=>z i.val).card:=by rw [card_image_of_injective _ hinj];simp
     _ ≤ (b1 t).card:=card_le_card fun _ hg=>by
         obtain ⟨i,_,rfl⟩:=mem_image.1 hg;have:=hzd 0 i.val;rw [hz0] at this
         exact (mb1 t _).2 (by simpa [dS] using (show dS 1 (z i.val) ≤ t by omega))
 have unb:∀ c K m0:ℕ,∃ m,m0 ≤ m ∧ K * (1 + Nat.log 2 (qD 1 (c * m)).card) < (qD 1 m).card :=
  fun c K m0=>by
     simp only [cball];by_contra hno;push Not at hno
     rcases Nat.eq_zero_or_pos c with rfl | hc
     · have h:=hno (max m0 K) (le_max_left _ _);have:=sb (max m0 K)
       have hb0:(b1 0).card = 1:=by simp [b1]
       rw [Nat.zero_mul,hb0] at h;simp at h;omega
     · let L1:=Nat.log 2 (S.card + 1) + 1
       have hS_lt:S.card + 1 ≤ 2 ^ L1:=(Nat.lt_pow_succ_log_self (by decide:1 < 2) _).le
       let A:=K * (1 + L1 * c)
       have hlin:∀ m,m0 ≤ m->(b1 m).card ≤ A * (m + 1):=fun m hm=>by
         have hpow:(b1 (c * m)).card ≤ 2 ^ (L1 * (c * m)) :=
          le_trans (b_pow (c * m)) (le_trans (Nat.pow_le_pow_left hS_lt (c * m))
           (le_of_eq (pow_mul 2 L1 (c * m)).symm))
         have hlog:=qcx hpow
         exact le_trans (hno m hm) (le_trans (mL K (aL hlog 1))
          (by dsimp [A];nlinarith [mL K (by nlinarith:1 + L1 * (c * m) ≤ (1 + L1 * c) * (m + 1))]))
       let D:=A * (c + 1);let k:=K * (D + 2) + 1;let t:=max m0 (2 * k);let m:=2 ^ t
       have hm_ge:m0 ≤ m:=le_trans (le_max_left _ _) Nat.lt_two_pow_self.le
       have hm1:m + 1 ≤ 2 ^ (t + 1):=by rw [pow_succ];have:=Nat.one_le_two_pow (n:=t);dsimp [m];omega
       have hDpow:D * 2 ^ (t + 1) ≤ 2 ^ (D + t + 1) :=
         le_trans (mR (2 ^ (t + 1)) (Nat.lt_two_pow_self (n:=D)).le)
          (le_of_eq (by simp [pow_add];ring))
       have hlog:Nat.log 2 (b1 (c * m)).card ≤ D + t + 1:=qcx
         (le_trans (hlin _ (le_trans hm_ge (Nat.le_mul_of_pos_left m hc)))
          (le_trans (by dsimp [D];nlinarith:A * (c * m + 1) ≤ D * (m + 1))
           (le_trans (mL D hm1) hDpow)))
       have hbd:2 ^ t ≤ k * (t + 1):=le_trans (le_trans (Nat.le_succ _) (sb m))
         (le_trans (hno m hm_ge) (le_trans (mL K (aL hlog 1))
          (le_trans (mL K (by nlinarith:1 + (D + t + 1) ≤ (D + 2) * (t + 1)))
           (by rw [<- mul_assoc];exact mR _ (by dsimp [k];omega)))))
       have:=qew (k:=k) (n:=t) (by omega) (le_max_right m0 (2 * k));omega
 let p:=mkB dS hd0 hd_eq0 hd_c hd_t hd_s z hzd
 let n:=mkB dS hd0 hd_eq0 hd_c hd_t hd_s (fun j=>z (-j)) fun i j=>by rw [hzd];omega
 exact ⟨S,h1S,hinvS,hclS,dS,hd0,hd_eq0,hd_c,hd_t,hd_l,hd_1,hd_s,qD,mball,fun _ _=>by rw [cball,cball],unb,z,hz0,hzd,p.bh,p.lip,p.onw,p.ray,p.r0,p.rst,p.rbh,p.rmg,
  n.bh,n.lip,n.onw,n.ray,n.r0,n.rst,n.rbh,n.rmg⟩
private def qao {G:Type} {n:ℕ} (hn:2 ≤ n) (y1 y2:G->Fin n):G->Fin n :=
 fun g=>if y1 g ≠ ⟨0,by omega⟩ then y1 g else y2 g
private lemma qdq {G:Type} [Group G] {ctx:Qa G} {n:ℕ} {hn:2 ≤ n}
   {f:(G->Fin n)->(G->Fin n)} {a:ℕ} (hloc:Qh ctx f a) (hz:f (qS hn) = qS hn)
   {y1 y2:G->Fin n}
   (hs:∀ t u v,(f^[t] y1) u ≠ ⟨0,by omega⟩->(f^[t] y2) v ≠ ⟨0,by omega⟩->2 * a < ctx.qH u v) :
   ∀ t,f^[t] (qao hn y1 y2) = qao hn (f^[t] y1) (f^[t] y2):=fun t=>by
 have st:∀ z1 z2:G->Fin n,(∀ u v,z1 u ≠ ⟨0,by omega⟩->z2 v ≠ ⟨0,by omega⟩->2 * a < ctx.qH u v)->f (qao hn z1 z2) = qao hn (f z1) (f z2):=fun z1 z2 hsp=>funext fun g=>by
   by_cases h1:∃ u ∈ ctx.qD g a,z1 u ≠ ⟨0,by omega⟩
   · obtain ⟨u,hu,hul⟩:=h1
     have h2:∀ h ∈ ctx.qD g a,z2 h = ⟨0,by omega⟩:=fun h hh=>by
       by_contra hn2;have:=hsp u h hul hn2;rw [ctx.qO] at hu hh
       have:=ctx.qJ u g h;rw [ctx.qK u g] at this;omega
     have e1:f (qao hn z1 z2) g = f z1 g:=hloc _ _ g fun h hh=>by
       dsimp [qao];split_ifs with hy
       · rw [hy,h2 h hh]
       · rfl
     have hz2:f z2 g = ⟨0,by omega⟩:=by rw [hloc z2 (qS hn) g h2,hz];rfl
     rw [e1];dsimp [qao];rw [hz2];split_ifs with h
     · exact h
     · rfl
   · push Not at h1
     have e2:f (qao hn z1 z2) g = f z2 g:=hloc _ _ g fun h hh=>by
       dsimp [qao];rw [if_neg (not_not.2 (h1 h hh))]
     have hz1:f z1 g = ⟨0,by omega⟩:=by rw [hloc z1 (qS hn) g h1,hz];rfl
     rw [e2];dsimp [qao];rw [if_neg (not_not.2 hz1)]
 induction t with
 | zero=>rfl
 | succ t ih=>rw [iS' f t,ih,st _ _ (hs t),<- iS' f t,<- iS' f t]
private lemma qbq {α:Type*} {F Qt:α->α} (hl:∀ x,Qt (F x) = x)
  (hr:∀ x,F (Qt x) = x) (a b:ℕ) (x:α):Qt^[b] (F^[a] x) = F^[a] (Qt^[b] x):=by
 have hc:∀ k y,F^[k] (Qt^[k] y) = y:=fun k=>Nat.rec (fun _=>rfl)
  (fun _ ih _=>by rw [iS',iS,ih,hr]) k
 have hc':∀ k y,Qt^[k] (F^[k] y) = y:=fun k=>Nat.rec (fun _=>rfl)
  (fun _ ih _=>by rw [iS',iS,ih,hl]) k
 calc Qt^[b] (F^[a] x) = Qt^[b] (F^[a] (F^[b] (Qt^[b] x))):=by rw [hc]
  _ = Qt^[b] (F^[b] (F^[a] (Qt^[b] x))):=by rw [<- iA,<- iA,Nat.add_comm]
  _ = F^[a] (Qt^[b] x):=hc' _ _
private lemma qdg {G A:Type*} [Group G] {F:(G->A)->(G->A)}
  (hs:∀ g x,F (shift g x) = shift g (F x)) (k:ℕ) (g:G) (x:G->A) :
  F^[k] (shift g x) = shift g (F^[k] x):=by
 induction k generalizing x with | zero=>rfl | succ _ ih=>rw [iS,iS,hs,ih]
private lemma qeN {G:Type} [Group G] {ctx:Qa G} {n:ℕ} {hn:2 ≤ n}
   {F:(G->Fin n)->(G->Fin n)} {a R0:ℕ} (hloc:Qh ctx F a) (hz:F (qS hn) = qS hn)
   {w:G->Fin n} (hw:∀ g,w g ≠ ⟨0,by omega⟩->ctx.qH g 1 ≤ R0) :
   ∀ t g,(F^[t] w) g ≠ ⟨0,by omega⟩->ctx.qH g 1 ≤ R0 + t * a:=fun t=>by
 induction t with
 | zero=>simpa using hw
 | succ t ih =>
   intro g hg;by_contra hgt;push Not at hgt
   have hag:∀ h ∈ ctx.qD g a,(F^[t] w) h = qS hn h:=fun h hh=>by
    by_contra hne;have:=ih h hne;rw [ctx.qO] at hh
    have:=ctx.qJ g h 1;rw [show (t + 1) * a = t * a + a by ring] at hgt;omega
   rw [iS',hloc _ _ g hag,hz] at hg;exact hg rfl
private lemma qd2 {G:Type} [Group G] [DecidableEq G] (ctx:Qa G) (D0:ℕ)
   (S:Finset G) (u0:G) (hu0:u0 ∈ S):(∀ u ∈ S,ctx.qH u0 u ≤ S.card * D0) ∨ ∃ S1 S2:Finset G,S1.Nonempty ∧ S2.Nonempty ∧ Disjoint S1 S2 ∧ S1 ∪ S2 = S ∧ ∀ u ∈ S1,∀ v ∈ S2,D0 < ctx.qH u v:=by
 let st:Finset G->Finset G:=fun A=>A ∪ S.filter fun v=>∃ u ∈ A,ctx.qH u v ≤ D0
 let C:ℕ->Finset G:=fun k=>st^[k] {u0}
 have hsub:∀ k,C k ⊆ S:=fun k=>Nat.rec (by simpa [C] using singleton_subset_iff.2 hu0)
   (fun k ih _ hv=>by
     rw [show C (k + 1) = st (C k) from iS' st k {u0}] at hv
     exact (mem_union.1 hv).elim (fun h=>ih h) fun h=>(mem_filter.1 h).1) k
 have hmo:∀ k,C k ⊆ C (k + 1):=fun k=>by
   rw [show C (k + 1) = st (C k) from iS' st k {u0}];exact subset_union_left
 have hdi:∀ k,∀ u ∈ C k,ctx.qH u0 u ≤ k * D0:=fun k=>Nat.rec
   (fun _ hu=>by simp [C] at hu;subst hu;simp [ctx.vf])
   (fun k ih v hv=>by
     rw [show C (k + 1) = st (C k) from iS' st k {u0}] at hv
     rcases mem_union.1 hv with h1 | h2
     · have:=ih v h1;rw [Nat.succ_mul];omega
     · obtain ⟨u,hu,_⟩:=(mem_filter.1 h2).2
       have:=ih u hu;have:=ctx.qJ u0 u v;rw [Nat.succ_mul];omega) k
 have hst:∃ k < S.card,C (k + 1) = C k:=by
   by_contra hno;push Not at hno
   have hc:∀ k ≤ S.card,k + 1 ≤ (C k).card:=fun k=>Nat.rec (fun _=>by simp [C])
     (fun k ih hk=>by
       have hlt:(C k).card < (C (k + 1)).card:=card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hmo k,(hno k (by omega)).symm⟩)
       have:=ih (by omega);exact Nat.succ_le_of_lt (lt_of_le_of_lt this hlt)) k
   have:=hc S.card le_rfl;have:=card_le_card (hsub S.card);omega
 obtain ⟨k,hk,hEq⟩:=hst
 by_cases hfull:C k = S
 · exact Or.inl fun u hu=>le_trans (hdi k u (hfull.symm ▸ hu)) (mR _ hk.le)
 · refine Or.inr ⟨C k,S \ C k,⟨u0,Nat.rec (by simp [C]) (fun k ih=>hmo k ih) k⟩,?_,disjoint_sdiff,union_sdiff_of_subset (hsub k),fun u hu v hv=>?_⟩
   · obtain ⟨v,hvS,hvC⟩:=exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hsub k,hfull⟩)
     exact ⟨v,mem_sdiff.2 ⟨hvS,hvC⟩⟩
   · by_contra hle;push Not at hle
     have hv1:v ∈ C (k + 1):=by
       rw [show C (k + 1) = st (C k) from iS' st k {u0}]
       exact mem_union_right _ (mem_filter.2 ⟨(mem_sdiff.1 hv).1,u,hu,hle⟩)
     rw [hEq] at hv1;exact (mem_sdiff.1 hv).2 hv1
theorem qdm {G:Type} [Group G] (ctx:Qa G) (n:ℕ) (hn:2 ≤ n) :
  QI ctx n hn:=by
 refine ⟨fun htor F Qt a hl hr hshF hshFi hzF hzFi hlocF hlocFi hlvF hlvFi=>?_⟩
 classical
 let z0:Fin n:=⟨0,by omega⟩
 have hcan:∀ k y,Qt^[k] (F^[k] y) = y:=fun k=>Nat.rec (fun _=>rfl)
  (fun _ ih _=>by rw [iS',iS,ih,hl]) k
 have hcan':∀ k y,F^[k] (Qt^[k] y) = y:=fun k=>Nat.rec (fun _=>rfl)
  (fun _ ih _=>by rw [iS',iS,ih,hr]) k
 have hmul:∀ {x:G->Fin n} {P:ℕ},F^[P] x = x->∀ q,F^[q * P] x = x:=fun {x P} hP q =>
  Nat.rec (by simp) (fun q ih=>by rw [show (q + 1) * P = q * P + P by ring,iA,hP,ih]) q
 have ind:∀ m,∃ B,∀ x,Qb hn x->qL hn x = m->∃ P,0 < P ∧ F^[P] x = x ∧ ∀ t g,(F^[t] x) g ≠ z0->∃ q,x q ≠ z0 ∧ ctx.qH g q ≤ B:=fun m=>by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hmp
    · refine ⟨0,fun x hx hc=>?_⟩
      have hxz:x = qS hn:=funext fun g=>by
        by_contra hne;have:g ∈ jw hn x:=hne;rw [(Set.ncard_eq_zero hx).1 hc] at this;exact this
      subst hxz
      have hi:∀ t,F^[t] (qS hn) = qS hn:=fun t=>Nat.rec rfl (fun _ ih=>by rw [iS',ih,hzF]) t
      exact ⟨1,Nat.one_pos,hi 1,fun t _ hg=>by rw [hi t] at hg;exact absurd rfl hg⟩
    · choose Bk hBk using fun k:Fin m=>ih k.val k.isLt
      let p:=univ.sup Bk
      let pF:=jW hn hlvF;let pFi:=jW hn hlvFi
      have hp:∀ k < m,∀ x,Qb hn x->qL hn x = k->∃ P,0 < P ∧ F^[P] x = x ∧ ∀ t g,(F^[t] x) g ≠ z0->∃ q,x q ≠ z0 ∧ ctx.qH g q ≤ p :=
        fun k hk x hx hc=>by
          obtain ⟨P,hP,hper,hd⟩:=hBk ⟨k,hk⟩ x hx hc
          exact ⟨P,hP,hper,fun t g hg=>by
            obtain ⟨q,hq,hdq⟩:=hd t g hg
            exact ⟨q,hq,le_trans hdq (le_sup (f:=Bk) (mem_univ (⟨k,hk⟩:Fin m)))⟩⟩
      let D0:=2 * p + 2 * a + 1;let R0:=2 * m * D0
      let pad:(ctx.qD 1 R0->Fin n)->G->Fin n:=fun c g=>if h:g ∈ ctx.qD 1 R0 then c ⟨g,h⟩ else z0
      let B_B:=univ.sup fun c:ctx.qD 1 R0->Fin n =>
        if h:∃ P,0 < P ∧ F^[P] (pad c) = pad c then R0 + h.choose * a else 0
      refine ⟨max p B_B,fun x hx hcard=>?_⟩
      by_cases hsp:∃ t0 S1 S2,Finset.Nonempty S1 ∧ Finset.Nonempty S2 ∧ Disjoint S1 S2 ∧ ((S1 ∪ S2:Finset G):Set G) = jw hn (F^[t0] x) ∧ ∀ u ∈ S1,∀ v ∈ S2,D0 < ctx.qH u v
      · obtain ⟨t0,S1,S2,h1n,h2n,hdj,hun,hfar⟩:=hsp
        let y:=F^[t0] x;let sub:Finset G->G->Fin n:=fun T g=>if g ∈ T then y g else z0
        let y1:=sub S1;let y2:=sub S2
        have hs_set:∀ T:Finset G,(∀ g ∈ T,g ∈ jw hn y)->jw hn (sub T) = (T:Set G):=fun T hT=>by
          ext g;simp only [jw,sub,Set.mem_ofPred_eq,mem_coe]
          by_cases hg:g ∈ T
          · have:y g ≠ z0:=hT g hg;simp [hg,this,z0]
          · simp [hg,z0]
        have hy1s:jw hn y1 = (S1:Set G):=hs_set S1 fun _ hg=>by rw [<- hun];exact mem_union_left _ hg
        have hy2s:jw hn y2 = (S2:Set G):=hs_set S2 fun _ hg=>by rw [<- hun];exact mem_union_right _ hg
        have hy1f:Qb hn y1:=by show (jw hn y1).Finite;rw [hy1s];exact S1.finite_toSet
        have hy2f:Qb hn y2:=by show (jw hn y2).Finite;rw [hy2s];exact S2.finite_toSet
        have hyc:=(pF t0 x hx).2.trans hcard
        have h1p:0 < qL hn y1:=by rw [qL,hy1s,Set.ncard_coe_finset];exact h1n.card_pos
        have h2p:0 < qL hn y2:=by rw [qL,hy2s,Set.ncard_coe_finset];exact h2n.card_pos
        have hsum:qL hn y1 + qL hn y2 = m:=by
          rw [<- hyc,qL,qL,qL,hy1s,hy2s,<- hun,coe_union,Set.ncard_union_eq (disjoint_coe.2 hdj) S1.finite_toSet S2.finite_toSet]
        have hye:y = qao hn y1 y2:=funext fun g=>by
          dsimp [qao,y1,y2,sub];by_cases h1:g ∈ S1
          · have:y g ≠ z0:=by change g ∈ jw hn y;rw [<- hun];exact mem_union_left _ h1
            simp [h1,this,z0]
          · by_cases h2:g ∈ S2
            · simp [h1,h2,z0]
            · have:y g = z0:=by
               by_contra hn';change g ∈ jw hn y at hn';rw [<- hun] at hn'
               exact (mem_union.1 hn').elim h1 h2
              simp [h1,h2,this,z0]
        obtain ⟨P1,hP1,hp1,hd1⟩:=hp (qL hn y1) (by omega) y1 hy1f rfl
        obtain ⟨P2,hP2,hp2,hd2⟩:=hp (qL hn y2) (by omega) y2 hy2f rfl
        have hso:∀ (g1 g2:(G->Fin n)->(G->Fin n)),(∀ t u,(g1^[t] y1) u ≠ z0->∃ q,y1 q ≠ z0 ∧ ctx.qH u q ≤ p)->(∀ t v,(g2^[t] y2) v ≠ z0->∃ q,y2 q ≠ z0 ∧ ctx.qH v q ≤ p) ->
            ∀ t u v,(g1^[t] y1) u ≠ z0->(g2^[t] y2) v ≠ z0->2 * a < ctx.qH u v :=
          fun _ _ d1 d2 t u v hu hv=>by
            obtain ⟨q1,hq1,_⟩:=d1 t u hu;obtain ⟨q2,hq2,_⟩:=d2 t v hv
            have:=hfar q1 (by change q1 ∈ (S1:Set G);rw [<- hy1s];exact hq1)
              q2 (by change q2 ∈ (S2:Set G);rw [<- hy2s];exact hq2)
            have h1:=ctx.qJ q1 u q2;have:=ctx.qJ u v q2
            rw [ctx.qK q1 u] at h1;omega
        have hsf:∀ t,F^[t] y = qao hn (F^[t] y1) (F^[t] y2):=fun t=>by
          rw [hye];exact qdq hlocF hzF (hso F F hd1 hd2) t
        have hsi:∀ t,Qt^[t] y = qao hn (Qt^[t] y1) (Qt^[t] y2):=fun t=>by
          rw [hye];exact qdq hlocFi hzFi (hso Qt Qt
            (fun r g hg=>by obtain ⟨s,hs⟩:=qay hl hP1 hp1 r;exact hd1 s g (hs ▸ hg))
            (fun r g hg=>by obtain ⟨s,hs⟩:=qay hl hP2 hp2 r;exact hd2 s g (hs ▸ hg))) t
        let x1:=Qt^[t0] y1;let x2:=Qt^[t0] y2
        have hxe:x = qao hn x1 x2:=by have:=hsi t0;rwa [show Qt^[t0] y = x from hcan t0 x] at this
        have hpx1:F^[P1] x1 = x1:=by dsimp [x1];rw [<- qbq hl hr,hp1]
        have hpx2:F^[P2] x2 = x2:=by dsimp [x2];rw [<- qbq hl hr,hp2]
        have hPp:=Nat.mul_pos hP1 hP2
        have hpx:F^[P1 * P2] x = x:=by
          calc F^[P1 * P2] x = Qt^[t0] (F^[P1 * P2] (F^[t0] x)):=by rw [qbq hl hr,hcan]
            _ = Qt^[t0] (qao hn (F^[P1 * P2] y1) (F^[P1 * P2] y2)):=by rw [hsf]
            _ = Qt^[t0] y:=by rw [show P1 * P2 = P2 * P1 by ring,hmul hp1,show P2 * P1 = P1 * P2 by ring,hmul hp2,<- hye]
            _ = x:=hcan t0 x
        have h1f:=pFi t0 y1 hy1f
        have h2f:=pFi t0 y2 hy2f
        have h1c:qL hn x1 = qL hn y1:=h1f.2
        have h2c:qL hn x2 = qL hn y2:=h2f.2
        obtain ⟨_,_,_,hdx1⟩:=hp (qL hn x1) (by omega) x1 h1f.1 rfl
        obtain ⟨_,_,_,hdx2⟩:=hp (qL hn x2) (by omega) x2 h2f.1 rfl
        refine ⟨P1 * P2,hPp,hpx,fun t g hg=>?_⟩
        let k:=t + t0 * (P1 * P2) - t0
        have hle:t0 ≤ t + t0 * (P1 * P2):=le_trans (Nat.le_mul_of_pos_right t0 hPp) (Nat.le_add_left _ _)
        have hsb:∀ {z xi:G->Fin n},z = F^[t0] xi->F^[t0 * (P1 * P2)] xi = xi->F^[k] z = F^[t] xi :=
          fun hz hpm=>by rw [hz,<- iA,Nat.sub_add_cancel hle,iA,hpm]
        have hfx:F^[t] x = qao hn (F^[t] x1) (F^[t] x2):=by
          rw [<- hsb rfl (hmul hpx t0),hsf k,hsb (hcan' t0 y1).symm (by rw [show t0 * (P1 * P2) = (t0 * P2) * P1 by ring,hmul hpx1]),
            hsb (hcan' t0 y2).symm (by rw [show t0 * (P1 * P2) = (t0 * P1) * P2 by ring,hmul hpx2])]
        rw [hfx] at hg;dsimp [qao] at hg
        by_cases h1:(F^[t] x1) g ≠ z0
        · obtain ⟨q,hq,hd⟩:=hdx1 t g h1
          exact ⟨q,by rw [hxe];dsimp [qao];rw [if_pos hq];exact hq,le_trans hd (le_max_left _ _)⟩
        · push Not at h1;rw [if_neg (not_not.2 h1)] at hg;obtain ⟨q,hq,hd⟩:=hdx2 t g hg
          exact ⟨q,by
            rw [hxe];dsimp [qao];split_ifs with hq1
            · exact hq
            · exact hq1,le_trans hd (le_max_left _ _)⟩
      · push Not at hsp
        have hdm:∀ t u v,(F^[t] x) u ≠ z0->(F^[t] x) v ≠ z0->ctx.qH u v ≤ R0:=fun t u v hu hv=>by
          have hf:=pF t x hx;let S:=hf.1.toFinset
          have hSe:(S:Set G) = jw hn (F^[t] x):=by ext;exact hf.1.mem_toFinset
          have hSc:S.card = m:=by rw [<- hcard,<- hf.2,qL,<- hSe,Set.ncard_coe_finset]
          rcases qd2 ctx D0 S u (hf.1.mem_toFinset.2 hu) with hle | ⟨S1,S2,h1,h2,hdj,hun,hfar⟩
          · have:=hle v (hf.1.mem_toFinset.2 hv);rw [hSc] at this;dsimp [R0];nlinarith
          · obtain ⟨a1,ha1,a2,ha2,hle⟩:=hsp t S1 S2 h1 h2 hdj (by rw [hun,hSe])
            exact absurd hle (not_le_of_gt (hfar a1 ha1 a2 ha2))
        obtain ⟨g0,hg0⟩:=(Set.ncard_pos hx).1 (by rw [<- qL,hcard];exact hmp)
        let x0:=shift g0⁻¹ x
        have hx0b:∀ g,x0 g ≠ z0->ctx.qH g 1 ≤ R0:=fun g hg=>by
          have:=hdm 0 (g0 * g) g0 (by simpa [x0,shift] using hg) hg0
          rwa [show ctx.qH (g0 * g) g0 = ctx.qH g 1 by simpa using ctx.vm g0 g 1] at this
        let c0:ctx.qD 1 R0->Fin n:=fun u=>x0 u.val
        have hpad:pad c0 = x0:=funext fun g=>by
          by_cases hg:g ∈ ctx.qD 1 R0;· simp [pad,c0,hg]
          simp only [pad,dif_neg hg];by_contra hne
          exact hg ((ctx.qO 1 g R0).2 (by rw [ctx.qK];exact hx0b g (Ne.symm hne)))
        have hx0p:∃ P,0 < P ∧ F^[P] x0 = x0:=by
          choose gt hgt using fun t:ℕ =>
            (Set.ncard_pos (pF t x0 (qbB hn g0⁻¹ hx)).1).1
              (by rw [<- qL,(pF t x0 (qbB hn g0⁻¹ hx)).2,qdJ,hcard];exact hmp)
          let wt:ℕ->G->Fin n:=fun t=>shift (gt t)⁻¹ (F^[t] x0)
          have hwb:∀ t g,wt t g ≠ z0->g ∈ ctx.qD 1 R0:=fun t g hg=>by
            have h1:(F^[t] x) (g0 * (gt t * g)) ≠ z0:=by
              have:(F^[t] x0) (gt t * g) ≠ z0:=by simpa [wt,shift] using hg
              rw [qdg hshF t g0⁻¹ x] at this;simp only [shift,inv_inv] at this;exact this
            have h2:(F^[t] x) (g0 * gt t) ≠ z0:=by
              have:(F^[t] x0) (gt t) ≠ z0:=hgt t
              rw [qdg hshF t g0⁻¹ x] at this;simp only [shift,inv_inv] at this;exact this
            have hd:=hdm t _ _ h1 h2
            rw [ctx.vm,ctx.qK,ctx.vj] at hd;exact (ctx.qO 1 g R0).2 hd
          let φ:ℕ->(ctx.qD 1 R0->Fin n):=fun t u=>wt t u.val
          obtain ⟨y,hy⟩:=Finite.exists_infinite_fiber φ
          have hyi:=Set.infinite_coe_iff.1 hy;obtain ⟨t1,ht1⟩:=hyi.nonempty
          obtain ⟨t2,ht2,hne⟩:=(hyi.sdiff (Set.finite_singleton t1)).nonempty
          have hwte:∀ s1 s2,φ s1 = φ s2->wt s1 = wt s2:=fun s1 s2 he=>funext fun g=>by
            by_cases hg:g ∈ ctx.qD 1 R0;· exact congrFun he ⟨g,hg⟩
            have h1:wt s1 g = z0:=by by_contra h;exact hg (hwb s1 g h)
            have h2:wt s2 g = z0:=by by_contra h;exact hg (hwb s2 g h)
            rw [h1,h2]
          have hφ:φ t1 = φ t2:=by rw [Set.mem_preimage,Set.mem_singleton_iff] at ht1 ht2;exact ht1.trans ht2.symm
          obtain ⟨s1,s2,hs_lt,hweq⟩:∃ s1 s2,s1 < s2 ∧ wt s1 = wt s2 :=
            (lt_or_gt_of_ne (by simpa using hne:t2 ≠ t1).symm).elim
              (fun h=>⟨t1,t2,h,hwte t1 t2 hφ⟩) (fun h=>⟨t2,t1,h,hwte t2 t1 hφ.symm⟩)
          let d:=s2 - s1;let gs:=gt s2 * (gt s1)⁻¹
          have hstep:F^[d] (F^[s1] x0) = shift gs (F^[s1] x0):=by
            have h1:F^[s2] x0 = shift gs (F^[s1] x0):=funext fun g=>by
              have:=congrFun (congrArg (shift (gt s2)) hweq.symm) g
              simpa [wt,gs,shift,mul_assoc] using this
            rwa [show s2 = d + s1 by omega,iA] at h1
          have hpow:∀ q,F^[q * d] (F^[s1] x0) = shift (gs ^ q) (F^[s1] x0):=fun q=>Nat.rec
            (funext fun _=>by simp [shift]) (fun q ih=>by
              rw [show (q + 1) * d = d + q * d by ring,iA,ih,qdg hshF,hstep]
              funext _;simp [shift,pow_succ,mul_assoc]) q
          let o:=orderOf gs
          have hps:F^[o * d] (F^[s1] x0) = F^[s1] x0:=by rw [hpow o,pow_orderOf_eq_one gs];funext _;simp [shift]
          exact ⟨o * d,Nat.mul_pos (orderOf_pos_iff.2 (htor gs)) (by omega),by
            calc F^[o * d] x0 = Qt^[s1] (F^[o * d] (F^[s1] x0)):=by rw [qbq hl hr,hcan]
              _ = x0:=by rw [hps,hcan]⟩
        obtain ⟨P0,hP0p,hP0e⟩:=hx0p
        have hPe:F^[P0] x = x:=by
          have:=congrArg (shift g0) hP0e
          rwa [<- qdg hshF,show shift g0 x0 = x from funext fun _=>by simp [x0,shift]] at this
        have hc0:∃ P,0 < P ∧ F^[P] (pad c0) = pad c0:=⟨P0,hP0p,by rwa [hpad]⟩
        refine ⟨P0,hP0p,hPe,fun t g hg=>⟨g0,hg0,?_⟩⟩
        have hg0':(F^[t] (pad c0)) (g0⁻¹ * g) ≠ z0:=by
          rw [hpad,qdg hshF,shift,inv_inv,show g0 * (g0⁻¹ * g) = g by group];exact hg
        have hmod:F^[t] (pad c0) = F^[t % hc0.choose] (pad c0):=by
          conv_lhs=>rw [show t = t % hc0.choose + (t / hc0.choose) * hc0.choose by
            rw [Nat.mul_comm,Nat.mod_add_div]]
          rw [iA,hmul hc0.choose_spec.2]
        rw [hmod] at hg0'
        have hdist:=qeN hlocF hzF (by rw [hpad];exact hx0b) _ _ hg0'
        have hleB:R0 + hc0.choose * a ≤ B_B:=by
          simpa [hc0] using le_sup (f:=fun c:ctx.qD 1 R0->Fin n =>
            if h:∃ P,0 < P ∧ F^[P] (pad c) = pad c then R0 + h.choose * a else 0) (mem_univ c0)
        rw [show ctx.qH g g0 = ctx.qH (g0⁻¹ * g) 1 by simpa using (ctx.vm g0⁻¹ g g0).symm]
        exact le_trans hdist (le_trans (aL (mR a
          (Nat.mod_lt t hc0.choose_spec.1).le) R0) (le_trans hleB (le_max_right _ _)))
 choose dB hdB using ind;exact ⟨dB,fun x hx=>hdB (qL hn x) x hx rfl⟩
end OMA.MO364509.Qab
namespace OMA.MO364509.Qah
open Classical Function Finset Int OMA.S_mo_364509 OMA.MO364509.V9
abbrev CX:=Qa
abbrev F (G:Type) (n:ℕ):=G->Fin n
noncomputable abbrev cp {p:Prop}:=Classical.propDecidable p
abbrev FC:=Fintype.card_fin
abbrev lg:=Nat.log
abbrev lM:=@Nat.le_mul_of_pos_right
abbrev mT:=@Nat.mul_lt_mul_of_pos_right
abbrev lR:=@Nat.le_of_mul_le_mul_right
abbrev aL:=@Nat.add_le_add
abbrev qv:=@card_sdiff_add_card_eq_card
noncomputable abbrev eF:=@Fintype.equivFinOfCardEq
abbrev mr:=@Nat.mul_le_mul_right
abbrev ml:=@Nat.mul_le_mul_left
abbrev qw:=@Nat.pow_le_pow_right
abbrev tB:=Nat.testBit
abbrev o2:=@Nat.one_le_two_pow
abbrev mL:=@mul_left_cancel
abbrev cA:=@congrArg
abbrev cE:=@card_le_card
abbrev mF:=@mem_filter
abbrev mS:=@mem_sdiff
abbrev mU:=@mem_univ
abbrev sK:=@sum_const
abbrev sG:=@sum_congr
abbrev dJ:=@disjoint_left
abbrev sQ:=@smul_eq_mul
abbrev mI:=@mem_image
abbrev dP:=@dvd_pow_self
abbrev lT:=@le_trans
abbrev mA:=@mul_assoc
abbrev lO:=@lt_or_gt_of_ne
abbrev lL:=@lt_of_lt_of_le
abbrev qx:=@card_erase_of_mem
abbrev qy:=@card_image_of_injective
abbrev qz:=@Nat.le_mul_of_pos_left
abbrev j0:=@mem_union_left
abbrev je:= @Fintype.sum_sum_type
abbrev jf:= @Fintype.sum_prod_type
abbrev z0 {n:ℕ}(hn:2<=n):Fin n:=⟨0,by omega⟩
abbrev z1 {n:ℕ}(hn:2<=n):Fin n:=⟨1,by omega⟩
lemma zO {n:ℕ}(hn:2<=n):z1 hn≠ z0 hn:=λh=>by have:(1:ℕ)=0:=cA Fin.val h;omega
lemma uG {G:Type}{n:ℕ}(f:G->Fin n){a b:G}(v:Fin n) (h:b≠ a):update f a v b=f b:=
 update_of_ne h v f
lemma iE {G:Type}[Group G] {v a b:G}(h:v⁻¹*a=b):a=v*b:=by rw[<-h];group
lemma pP (n:ℕ):0 < 2^n:=Nat.pow_pos (by omega)
lemma ql {p q:Prop}{ip:Decidable p}{iq:Decidable q}(h:p=q): @decide p ip= @decide q iq:=by subst h;rw[Subsingleton.elim ip iq]
lemma qk {α:Type*}(A:Finset α) (p:α->Prop) [DecidablePred p]:A.filter (λx=>@decide (p x) cp)=A.filter p:=by ext;simp
lemma qj {α:Type*}[Fintype α] [DecidableEq α] (A:Finset α):#(univ \ A)+#A=Fintype.card α:=by simpa[card_univ] using qv (subset_univ A)
def ri:Fin 3->ℤ | ⟨0,_⟩=>0|⟨1,_⟩=>1|⟨2,_⟩=>3
lemma r3:∀t:Fin 3,(ri t).natAbs<=3:=by decide
lemma j8:∀a b:Fin 3,(ri a-ri b).natAbs<=3:=by decide
lemma r0:∀a b:Fin 3,(ri a-ri b).natAbs=0->a=b:=by decide
lemma j9:∀a:Fin 3,1<=(ri a-ri (if a=0 then 1 else 0)).natAbs∧(ri a-ri (if a=0 then 1 else 0)).natAbs<=3:=by decide
lemma jc:∀a b c:Fin 3,(ri a-ri b).natAbs=1->(ri a-ri c).natAbs=3->a=0:=by decide
lemma jd:∀a b c:Fin 3,(ri a-ri b).natAbs=1->(ri b-ri c).natAbs=2->(ri a-ri c).natAbs=3->a=0∧ b=1∧ c=2:=by decide
lemma eS {G:Type}[Group G] (x:CX G) (o i k:ℕ) (hio:i<=o) (hk:k*x.b 3<=x.b o-x.b i):
 ∃f:Fin k->G,Injective f∧(∀a,i < x.qH 1 (f a)∧ x.qH 1 (f a)<=o)∧(∀a b,a≠ b->3 < x.qH (f a) (f b)):=by
 let A:=x.qD 1 o \ x.qD 1 i
 let V:=A.powerset.filter λQ=>∀u∈Q,∀v∈Q,u≠ v->3 < x.qH u v
 obtain⟨P,pm,px_⟩:=exists_max_image V card ⟨∅,by simp[V]⟩
 simp only[V,mF,mem_powerset] at pm
 have cv:A⊆P.biUnion λu=>x.qD u 3:=λg hg=>by
  by_contra hn;simp[mem_biUnion,not_exists,not_and,x.qO,not_le] at hn
  have gP:g∉P:=λhm=>by have:=hn g hm;rw[x.vf] at this;omega
  have hle:=px_ (insert g P) <| by
   simp only[V,mF,mem_powerset];refine⟨insert_subset hg pm.1,λu hu v hv huv=>?_⟩
   by_cases ug:u=g<;>by_cases vg:v=g
   . exact absurd (ug.trans vg.symm) huv
   . subst ug;rw[x.qK];exact hn v (by simpa[vg] using hv)
   . subst vg;exact hn u (by simpa[ug] using hu)
   . exact pm.2 u (by simpa[ug] using hu) v (by simpa[vg] using hv) huv
  rw[card_insert_of_notMem gP] at hle;omega
 have kP:k<=#P:=lR (hk.trans <| ((by rw[card_sdiff,inter_eq_left.2 (x.jl 1 hio),x.qbo,x.qbo];rfl):#(x.qD 1 o \ x.qD 1 i)=x.b o-x.b i).symm.le.trans <| (cE cv).trans <| card_biUnion_le.trans <| by rw[sG rfl λu _=>x.qbo u 3,sK,sQ];rfl) (x.qeH 3)
 let e:Fin #P≃P:=(eF (by simp)).symm
 let f (a:Fin k):G:=(e (Fin.castLE kP a)).val
 have hi:Injective f:=λ_ _ h=>Fin.ext (by simpa using cA Fin.val (e.injective (Subtype.ext h)))
 exact⟨f,hi,λa=>by have hm:=pm.1 (e (Fin.castLE kP a)).property;simp only[A,mS,x.qO,not_le] at hm;exact⟨hm.2,hm.1⟩,λ_ _ h=>pm.2 _ (e _).property _ (e _).property λhe=>h (hi he)⟩
lemma eP {G:Type}[Group G] (x:CX G) (u v:G) (t:ℕ) (ht:t<=x.qH u v):
 ∃p:Fin t->G,Injective p∧∀i:Fin t,x.qH u (p i)=i.val∧ x.qH (p i) v=x.qH u v-i.val:=by
 induction t generalizing u with
 | zero=>exact⟨Fin.elim0,λi=>Fin.elim0 i,λi=>Fin.elim0 i⟩
 | succ t ih=>cases t with
  | zero=>exact⟨λ_=>u,λ_ _ _=>Fin.ext (by omega),λi=>by
    have h0:i.val=0:=by omega
    exact⟨by rw[h0];exact x.vf u,by rw[h0,Nat.sub_zero]⟩⟩
  | succ t'=>
   obtain⟨w,vW,wU⟩:=x.qeA v u (x.qH v u-1) (by rw[x.qK];omega)
   have:x.qH w v=x.qH u v-1:=by rw[x.qK w v,vW,x.qK]
   have:x.qH u w=1:=by rwa[x.qK]
   obtain⟨p',_,hp'⟩:=ih w (by omega)
   let p (i:Fin (t'+2)):G:=if h:i.val=0 then u else p' ⟨i.val-1,by omega⟩
   have pD:∀i,x.qH u (p i)=i.val∧ x.qH (p i) v=x.qH u v-i.val:=λi=>by
    by_cases hi:i.val=0
    . dsimp[p];rw[if_pos hi,hi];exact⟨x.vf u,Nat.sub_zero _⟩
    . dsimp[p];rw[if_neg hi];obtain⟨h1,h2⟩:=hp' ⟨i.val-1,by omega⟩;dsimp at h1 h2
      have:=x.qJ u w (p' ⟨i.val-1,by omega⟩);have:=x.qJ u (p' ⟨i.val-1,by omega⟩) v;exact⟨by omega,by omega⟩
   exact⟨p,λi j h=>Fin.ext (by have:=(pD i).1;have:=(pD j).1;rw[h] at*;omega),pD⟩
lemma pS {p q r s:ℕ}(hpq:p < q) (rS_:r < s) (he:2^q-2^p=2^s-2^r):p=r∧ q=s:=by
 induction p generalizing q r s with
 | zero=>cases r with
  | zero=>have:1<=2^q:=o2;have:1<=2^s:=o2;exact⟨rfl,Nat.pow_right_injective (a:=2) (by omega) (show 2^q=2^s by omega)⟩
  | succ r'=>have:=dP 2 (show q≠ 0 by omega);have:=dP 2 (show r'+1≠ 0 by omega);have:=dP 2 (show s≠ 0 by omega);have:=qw (by omega:0 < 2) (le_of_lt rS_);have:1<=2^q:=o2;rw[pow_zero] at he;omega
 | succ p' ih=>cases r with
  | zero=>have:=dP 2 (show q≠ 0 by omega);have:=dP 2 (show p'+1≠ 0 by omega);have:=dP 2 (show s≠ 0 by omega);have:=qw (by omega:0 < 2) (le_of_lt hpq);have:1<=2^s:=o2;rw[pow_zero] at he;omega
  | succ r'=>cases q with|zero=>omega|succ q'=>cases s with|zero=>omega|succ s'=>
   obtain⟨h1,h2⟩:=ih (q:=q') (r:=r') (s:=s') (by omega) (by omega) (by simp[pow_succ] at he;omega);exact⟨by omega,by omega⟩
lemma pA {a b c d:ℕ}(hab:a≠ b) (hcd:c≠ d) (he:((2^a:ℤ)-2^b).natAbs=((2^c:ℤ)-2^d).natAbs):(a=c∧ b=d)∨(a=d∧ b=c):=by
 have hs:∀{x y z w:ℕ},x < y->z < w->((2^x:ℤ)-2^y).natAbs=((2^z:ℤ)-2^w).natAbs->x=z∧ y=w:=λ{x y z w} h1 h2 h=>by
  have hl:∀{u v:ℕ},u < v->((2^u:ℤ)-2^v).natAbs=2^v-2^u:=λ{u v} uv=>by
   rw[show (2^u:ℤ)-2^v= -((2^v-2^u:ℕ):ℤ) by rw[Nat.cast_sub (le_of_lt (Nat.pow_lt_pow_right (by omega) uv))];push_cast;ring,natAbs_neg,natAbs_natCast]
  exact pS h1 h2 ((hl h1).symm.trans (h.trans (hl h2)))
 have sw:∀x y:ℕ,((2^x:ℤ)-2^y).natAbs=((2^y:ℤ)-2^x).natAbs:=λ_ _=>by omega
 rcases lO hab with h1|h1<;>rcases lO hcd with h2|h2
 . exact Or.inl (hs h1 h2 he)
 . exact Or.inr (hs h1 h2 (he.trans (sw c d)))
 . exact Or.inr (hs h1 h2 ((sw b a).trans he)).symm
 . exact Or.inl (hs h1 h2 ((sw b a).trans (he.trans (sw c d)))).symm
lemma sB (m v:ℕ) (hv:v < 2^m):(∑k:Fin m,if tB v k.val then 2^k.val else 0)=v:=by
 have m2:∀s:Finset ℕ,∀f:ℕ->ℕ,(∑k∈s,2*f k)=2*∑k∈s,f k:=λs f=>by
  induction s using Finset.induction_on with|empty=>simp|insert a s ha ih=>rw[sum_insert ha,sum_insert ha,ih];ring
 rw[Fin.sum_univ_eq_sum_range (λi=>if tB v i then 2^i else 0)]
 induction m generalizing v with
 | zero=>simp at hv;simp[hv]
 | succ m ih=>
  rw[sum_range_succ',show (∑k∈range m,if tB v (k+1) then 2^(k+1) else 0)=2*∑k∈range m,if tB (v/2) k then 2^k else 0 by
   rw[<-m2];exact sG rfl λk _=>by rw[tB,Nat.testBit_succ,pow_succ];split_ifs<;>ring,
   ih (v/2) (Nat.div_lt_of_lt_mul (by rw[pow_succ] at hv;linarith)),pow_zero,tB,Nat.testBit_zero]
  have:=Nat.div_add_mod v 2;rcases Nat.mod_two_eq_zero_or_one v with h|h<;>simp[h]<;>omega
lemma eT (k s:ℕ) (hk:4*s+10<=k):
 ∃tr:Fin (2^k)->Fin (2^k)->Prop,(∀i,¬tr i i)∧(∀i j,i≠ j->tr i j∨ tr j i)∧(∀i j,tr i j->¬tr j i)∧
  (∀B:Finset (Fin (2^k)),#B<=s->∃c,c∉B∧∀t∈B,tr t c):=by
 set C:=2^k;let m:=C-s;let q:=2^s;let e:=s*k+1
 let E:=Fin C->Fin C->Bool
 let T (f:E) (i j:Fin C):Prop:=i≠ j∧ f (min i j) (max i j)=decide (i < j)
 let U (B W:Finset (Fin C)):=(univ:Finset E).filter λf=>∀c∈W,¬∀t∈B,T f t c
 let Q:=(univ:Finset (Fin C)).powersetCard s
 have hq:0 < q:=pP s
 have hb:∀B∈Q,#(U B (univ \ B))*q^m<=(q-1)^m*2^(C*C):=λB hB=>by
  have bS:#B=s:=(mem_powersetCard.1 hB).2
  have iD:∀W:Finset (Fin C),(∀c∈W,c∉B)->#(U B W)*q^#W<=(q-1)^#W*2^(C*C):=λW hW=>by
   induction W using Finset.induction_on with
   | empty=>simp only[Finset.card_empty,pow_zero,mul_one,one_mul];exact (cE (subset_univ _)).trans (by simp[E,pow_mul])
   | @insert c W hc ih=>
    have cB:c∉B:=hW c (mem_insert_self c W)
    have wB:∀x∈W,x∉B:=λx hx=>hW x (mem_insert_of_mem hx)
    let wn:B->Bool:=λt=>decide (t.val < c)
    let wf (f:E):B->Bool:=λt=>f (min t.val c) (max t.val c)
    let sf (f:E) (g:B->Bool):E:=λa b=>if a < b∧(a=c∨ b=c) then if h:(if a=c then b else a)∈B then g ⟨_,h⟩ else f a b else f a b
    have sp:∀f g (t:B),sf f g (min t.val c) (max t.val c)=g t:=λf g t=>by
     have hne:t.val≠ c:=λh=>cB (h ▸ t.property)
     rcases lO hne with h|h
     . simp[sf,min_eq_left h.le,max_eq_right h.le,h,ne_of_lt h,t.property]
     . simp[sf,min_eq_right h.le,max_eq_left h.le,h,t.property]
    have sw:∀f g t c',c'∈W->t∈B->sf f g (min t c') (max t c')=f (min t c') (max t c'):=λf g t c' hc' ht=>by
     have h1:t≠ c:=λh=>cB (h ▸ ht);have h2:c'≠ c:=λh=>hc (h ▸ hc')
     by_cases hlt:t < c'
     . simp[sf,min_eq_left hlt.le,max_eq_right hlt.le,h1,h2]
     . simp[sf,min_eq_right (le_of_not_gt hlt),max_eq_left (le_of_not_gt hlt),h1,h2]
    have hs:#(U B (insert c W))*q<=(q-1)*#(U B W):=by
     have hg:#(univ:Finset (B->Bool))=q:=by simp[q,bS]
     have he:#(univ.erase wn:Finset (B->Bool))=q-1:=by rw[qx (mU _),hg]
     conv_lhs=>rw[<-hg]
     conv_rhs=>rw[<-he]
     rw[<-card_product,<-card_product]
     refine card_le_card_of_injOn (λx=>(wf x.1,sf x.1 x.2)) (λ⟨f,g⟩ hx=>?_) (λ⟨f1,g1⟩ _ ⟨f2,g2⟩ _ he=>?_)
     . simp only[mem_coe,mem_product,mem_erase,mU,and_true,true_and,U,mF,forall_mem_insert] at hx ⊢
       exact⟨λhe=>hx.1 λt ht=>⟨λe=>cB (e ▸ ht),congrFun he ⟨t,ht⟩⟩,
        λc' hc' aL_=>hx.2 c' hc' λt ht=>by have hv:=aL_ t ht;exact⟨hv.1,by rw[<-sw f g t c' hc' ht];exact hv.2⟩⟩
     . simp[Prod.mk.injEq] at he
       refine Prod.ext (funext λa=>funext λb=>?_) (funext λt=>by have:=congrFun (congrFun he.2 (min t.val c)) (max t.val c);rwa[sp,sp] at this)
       have h2:=congrFun (congrFun he.2 a) b;dsimp[sf] at h2
       by_cases h0:a < b∧(a=c∨ b=c)
       . rcases h0.2 with rfl|rfl
         . by_cases hm:b∈B
           . have h1:=congrFun he.1 ⟨b,hm⟩;simpa[wf,min_eq_right h0.1.le,max_eq_left h0.1.le] using h1
           . simpa[h0.1,hm] using h2
         . by_cases hm:a∈B
           . have h1:=congrFun he.1 ⟨a,hm⟩;simpa[wf,min_eq_left h0.1.le,max_eq_right h0.1.le] using h1
           . simpa[h0.1,ne_of_lt h0.1,hm] using h2
       . simpa[h0] using h2
    rw[card_insert_of_notMem hc,pow_succ q,pow_succ (q-1)]
    calc _=(#(U B (insert c W))*q)*q^#W:=by ring
     _<=((q-1)*#(U B W))*q^#W:=mr _ hs
     _=(q-1)*(#(U B W)*q^#W):=by ring
     _<=(q-1)*((q-1)^#W*2^(C*C)):=ml _ (ih wB)
     _=_:=by ring
  have mW:#(univ \ B)=m:=by have:=qj B;rw[bS,FC] at this;dsimp[m];omega
  simpa[mW] using iD (univ \ B) λc hc=>(mS.1 hc).2
 have qC:#Q<=C^s:=by dsimp[Q];rw[card_powersetCard,card_univ,FC];exact (qz _ (Nat.factorial_pos s)).trans (Nat.descFactorial_eq_factorial_mul_choose C s ▸ Nat.descFactorial_le_pow C s)
 let A:=Q.biUnion λB=>U B (univ \ B)
 have aL_:#A*q^m<=C^s*(q-1)^m*2^(C*C):=by
  have hm:∀S:Finset (Finset (Fin C)),(∑B∈S,#(U B (univ \ B)))*q^m=∑B∈S,#(U B (univ \ B))*q^m:=λS=>by induction S using Finset.induction_on with|empty=>simp|insert a u ha ih=>rw[sum_insert ha,sum_insert ha,add_mul,ih]
  exact (mr _ card_biUnion_le).trans <| (hm Q).le.trans <| (sum_le_sum hb).trans <| by rw[sK,sQ,mA];exact mr _ qC
 have qE:q*e<=m:=by
  have hq4:∀t:ℕ,10<=t->4*t*t<=2^t:=λt ht=>by
   induction t with
   | zero=>omega
   | succ t ih=>
    by_cases h10:10<=t
    . have:=ih h10;rw[pow_succ];nlinarith
    . have h9:t=9:=by omega
      subst h9;norm_num
  have:=hq4 (k-s) (by omega)
  have:3*s<=k-s:=by omega
  have:k+1<=2*(k-s):=by omega
  have:s*(k+1)<=2*(k-s)*(k-s):=by nlinarith
  have h1:e+s<=2^(k-s):=by
   have:e+s=s*(k+1)+1:=by dsimp[e];ring
   nlinarith
  have:q*e+q*s<=C:=by rw[<-mul_add,show C=q*2^(k-s) by dsimp[q,C];rw[<-pow_add,show s+(k-s)=k by omega]];exact ml q h1
  have:s<=q*s:=qz _ hq;omega
 have mP:2^e*(q-1)^(q*e)<=q^(q*e):=by
  have h1:2*(q-1)^q<=q^q:=by
   cases hq':q with
   | zero=>exact absurd (hq' ▸ hq) (by omega)
   | succ a=>
    have hb':∀t:ℕ,a^(t+1)+(t+1)*a^t<=(a+1)^(t+1):=λt=>by
     induction t with
     | zero=>simp
     | succ t ih=>
      have:=ml (a+1) ih
      rw[show (a+1)*(a+1)^(t+1)=(a+1)^(t+2) by ring] at this
      exact (show a^(t+2)+(t+2)*a^(t+1)<=(a+1)*(a^(t+1)+(t+1)*a^t) by rw[show (a+1)*(a^(t+1)+(t+1)*a^t)=a^(t+2)+(t+2)*a^(t+1)+(t+1)*a^t by ring];exact Nat.le_add_right _ _).trans this
    have:=hb' a
    have:a^(a+1)<=(a+1)*a^a:=by rw[pow_succ,mul_comm];exact mr _ (Nat.le_succ a)
    rw[Nat.add_sub_cancel];omega
  induction e with
  | zero=>simp
  | succ e ih=>rw[pow_succ 2 e,show q*(e+1)=q*e+q by ring,pow_add,pow_add];calc _=(2^e*(q-1)^(q*e))*(2*(q-1)^q):=by ring
    _<=q^(q*e)*q^q:=Nat.mul_le_mul ih h1
 have sT:C^s*(q-1)^m < q^m:=by
  have hC:C^s < 2^e:=by dsimp[C,e];rw[<-pow_mul,mul_comm];exact Nat.pow_lt_pow_right (by omega) (by omega)
  obtain⟨δ,hδ⟩:=Nat.exists_eq_add_of_le qE
  have hqp:2^e*(q-1)^m<=q^m:=by rw[hδ,pow_add (q-1),pow_add q,<-mA];exact Nat.mul_le_mul mP (Nat.pow_le_pow_left (Nat.sub_le q 1) δ)
  rcases Nat.eq_zero_or_pos ((q-1)^m) with hz|hp
  . rw[hz,mul_zero];exact Nat.pow_pos hq
  . exact lL (mT hC hp) hqp
 have hl:#A < #(univ:Finset E):=Nat.lt_of_mul_lt_mul_right (a:=q^m) <| by
  rw[show #(univ:Finset E)=2^(C*C) by simp[E,pow_mul]]
  calc #A*q^m<=C^s*(q-1)^m*2^(C*C):=aL_
   _ < q^m*2^(C*C):=mT sT (pP (C*C))
   _=2^(C*C)*q^m:=mul_comm _ _
 obtain⟨f,_,fN⟩:=exists_mem_notMem_of_card_lt_card hl
 refine⟨T f,λ_ h=>h.1 rfl,
  λi j hne=>by rcases lO hne with h|h<;>(cases hv:f (min i j) (max i j)<;>simp[T,hne,hne.symm,h,not_lt_of_gt h,hv,min_comm,max_comm]),
  λi j h1 h2=>by dsimp[T] at h1 h2;rw[min_comm j i,max_comm j i] at h2;rcases lO h1.1 with h|h<;>simp[h,not_lt_of_gt h] at h1 h2<;>simp[h1] at h2,
  λB hB=>by
   have hsC:s<=C:=by have:s < 2^s:=Nat.lt_two_pow_self;have:=qw (by omega:0 < 2) (show s<=k by omega);omega
   obtain⟨U',uS,uC⟩:=exists_subset_card_eq (s:=univ \ B) (n:=s-#B) (by have:=qj B;rw[FC] at this;omega)
   have bC_:#(B∪U')=s:=by rw[card_union_of_disjoint (dJ.2 λ_ h1 h2=>(mS.1 (uS h2)).2 h1),uC];omega
   have nM:f∉U (B∪U') (univ \ (B∪U')):=λh=>fN (mem_biUnion.2 ⟨B∪U',mem_powersetCard.2 ⟨subset_univ _,bC_⟩,h⟩)
   simp only[U,mF,mU,true_and,mS] at nM;push Not at nM
   obtain⟨c,hc,hall'⟩:=nM
   exact⟨c,λh=>hc (j0 _ h),λt ht=>hall' t (j0 _ ht)⟩⟩
abbrev Sl (C kb M:ℕ):=((Fin (C+1)⊕Fin 2)⊕(Bool⊕(Fin 2×Fin 3×Fin kb×Bool)))⊕((Fin 2×Fin kb×Bool)⊕((Fin 2×Fin 3×Fin kb×Bool)⊕(Fin 2×Fin M)))
abbrev CC (C kc kb M:ℕ):=((Fin (2*C+3)×Fin 3)⊕(Fin C×Fin 3))⊕((Fin C×Fin kc)⊕(Fin C×Sl C kb M))
abbrev t2 (tr:Track):Fin 2:=match tr with|.upper=>0|.lower=>1
abbrev sM {C kb M}(i:Fin (C+1)):Sl C kb M:= .inl (.inl (.inl i))
abbrev sC {C kb M}(tr:Track):Sl C kb M:= .inl (.inl (.inr (t2 tr)))
abbrev sH {C kb M}(b:Bool):Sl C kb M:= .inl (.inr (.inl b))
abbrev sE {C kb M}(tr:Track) (f:Fin 3) (k:Fin kb) (b:Bool):Sl C kb M:= .inl (.inr (.inr (t2 tr,f,k,b)))
abbrev q0 {C kb M}(w:Fin 2) (k:Fin kb) (b:Bool):Sl C kb M:= .inr (.inl (w,k,b))
abbrev q1 {C kb M}(tr:Track) (f:Fin 3) (k:Fin kb) (b:Bool):Sl C kb M:= .inr (.inr (.inl (t2 tr,f,k,b)))
abbrev q2 {C kb M}(tr:Track) (i:Fin M):Sl C kb M:= .inr (.inr (.inr (t2 tr,i)))
structure CD {G:Type}[Group G] (x:CX G) (n:ℕ) (hn:2<=n) where
 b:ℕ
 hb:12 < b
 K:ℕ
 C:ℕ
 Ce:C=2^K
 hC:1<=C
 s:ℕ
 se:s=2+2*(x.b b/(b/4))
 f:Fin K->G
 fi:Injective f
 fd:∀i,12 < x.qH 1 (f i)∧ x.qH 1 (f i)<=b
 fs:∀i j,i≠ j->3 < x.qH (f i) (f j)
 tr:Fin C->Fin C->Prop
 tI:∀i,¬tr i i
 tT:∀i j,i≠ j->tr i j∨ tr j i
 tA:∀i j,tr i j->¬tr j i
 tG:∀T:Finset (Fin C),T.card<=s->∃I:Finset (Fin C),3<=#I∧ Disjoint I T∧∀c∈I,∀t∈T,tr t c
 r:ℕ
 R:ℕ
 D:ℕ
 L:ℕ
 J:ℕ
 M:ℕ
 hR:R=100*(C+1)*r
 hD:D=10^6*R
 hL:L=100*D
 hJ:J=100*L
 hM:1<=M
 rb:3*b < r/2
 rs:10*2^(2*C+2)+3<=r
 kb:ℕ
 hkb:kb=1+lg 2 (x.b (2*J))
 rS:ℕ
 Sr:rS=∑c:Fin C,(3+#((univ:Finset (Fin K)).filter λi=>tB c.val i.val))
 Me:M=3*(2*C+3)+rS+C*(C+1)+C*(1+6*kb)+8*kb
 o:Sl C kb M->G
 oi:Injective o
 od:∀sl,4*b+4 < x.qH 1 (o sl)∧ x.qH 1 (o sl)<=r/2-b-4
 os:∀a b,a≠ b->3 < x.qH (o a) (o b)
 eD:Fin (x.b D)≃{δ:G // δ∈x.qD 1 D}
 eL:Fin (x.b L)≃{δ:G // δ∈x.qD 1 L}
noncomputable def mD {G:Type}[Group G] (x:CX G) (n:ℕ) (hn:2<=n):CD x n hn:=by
 let b3:=x.b 3;let b12:=x.b 12;let b:=max 13 (max (40*b3) (5*b12+135*b3))
 have hb:12 < b:=lL (by omega) (le_max_left _ _)
 have hb40:40*b3<=b:=lT (le_max_left _ _) (le_max_right _ _)
 have hbb:5*b12+135*b3<=x.b b:=lT (lT (le_max_right _ _) (le_max_right _ _)) (le_of_lt (x.qd6 b))
 let kC:=(x.b b-x.b 12)/b3;let s:=2+2*(x.b b/(b/4))
 have hk:4*(s+2)+10<=kC:=by
  have:=lT (mr _ (Nat.div_le_div_left (show 10*b3<=b/4 by omega) (by have:=x.qeH 3;omega))) (Nat.div_mul_le_self (x.b b) (10*b3))
  have:=Nat.lt_div_mul_add (a:=x.b b-x.b 12) (x.qeH 3);have:=Nat.sub_add_cancel (show x.b 12<=x.b b by omega)
  exact lR (by dsimp[s,kC,b12,b3] at*;nlinarith) (x.qeH 3)
 have hc:=eS x b 12 kC (by omega) (Nat.div_mul_le_self _ _)
 let C:=2^kC;have ht:=eT kC (s+2) hk;let T_:=ht.choose;let H_:=ht.choose_spec.2.2.2
 let rS:=∑c:Fin C,(3+#((univ:Finset (Fin kC)).filter λi=>tB c.val i.val))
 let S0:=C+5+2*(3*(2*C+3)+rS+C*(C+1)+C);let S1:=28+2*(6*C+8);let i0:=4*b+4
 let cM:=8*10^12*(C+1)
 let rT_:=x.qdA cM (b3*(S0+S1)+x.b i0+1) (max (10*b+20) (10*2^(2*C+2)+3))
 let m':=rT_.choose;have hm':=rT_.choose_spec
 have hm1:10*b+20<=m':=lT (le_max_left _ _) hm'.1
 have hm2:10*2^(2*C+2)+3<=m':=lT (le_max_right _ _) hm'.1
 let m:=m'+b+4;let r:=2*m;let R:=100*(C+1)*r;let D:=10^6*R;let L:=100*D;let J:=100*L
 let kb:=1+lg 2 (x.b (2*J));let M:=3*(2*C+3)+rS+C*(C+1)+C*(1+6*kb)+8*kb
 let sc:=C+5+28*kb+2*M
 have pK:sc*b3<=x.b m' - x.b i0:=by
  have j2_:2*J<=cM*m':=by
   have:m<=2*m':=by dsimp[m];omega
   dsimp[J,L,D,R,r,cM];nlinarith
  have kL:kb<=1+lg 2 (x.b (cM*m')):=Nat.add_le_add_left (Nat.log_mono_right (x.qeD j2_)) 1
  have hA:(S0+S1*kb)*b3+x.b i0<=(b3*(S0+S1)+x.b i0)*(1+lg 2 (x.b (cM*m'))):=by
   have:S0*b3<=b3*S0*(1+lg 2 (x.b (cM*m'))):=by rw[mul_comm S0 b3];exact lM _ (by omega)
   have:S1*kb*b3<=b3*S1*(1+lg 2 (x.b (cM*m'))):=by rw[show S1*kb*b3=b3*S1*kb by ring];exact ml _ kL
   have:x.b i0<=x.b i0*(1+lg 2 (x.b (cM*m'))):=lM _ (by omega)
   linarith
  have hlt:=lt_of_le_of_lt (lT hA (mr _ (Nat.le_succ _))) hm'.2
  have sC1:sc=S0+S1*kb:=by dsimp[sc,S0,S1,M];ring
  rw[sC1];exact Nat.le_sub_of_add_le (le_of_lt hlt)
 have hs:=eS x m' i0 sc (by dsimp[i0];omega) pK
 let eI:Sl C kb M≃Fin sc:=eF (by simp[Sl];ring)
 have htg:∀B:Finset (Fin C),#B<=s->∃I:Finset (Fin C),3<=#I∧ Disjoint I B∧∀c∈I,∀t∈B,T_ t c:=λB hB=>by
  obtain⟨c1,hc1,h1⟩:=H_ B (by omega)
  obtain⟨c2,hc2,h2⟩:=H_ (insert c1 B) (by have:=card_insert_le c1 B;omega)
  obtain⟨c3,hc3,h3⟩:=H_ (insert c2 (insert c1 B)) (by have:=card_insert_le c2 (insert c1 B);have:=card_insert_le c1 B;omega)
  refine⟨{c1,c2,c3},by simp[show c1≠ c2 from λh=>hc2 (by simp[h]),show c1≠ c3 from λh=>hc3 (by simp[h]),show c2≠ c3 from λh=>hc3 (by simp[h])],
   dJ.2 λc hc hB'=>by simp at hc;rcases hc with rfl|rfl|rfl<;>simp_all,
   λc hc t ht'=>by simp at hc;rcases hc with rfl|rfl|rfl<;>[exact h1 t ht';exact h2 t (by simp[ht']);exact h3 t (by simp[ht'])]⟩
 exact CD.mk b hb kC C rfl o2 s rfl hc.choose hc.choose_spec.1 hc.choose_spec.2.1 hc.choose_spec.2.2
  T_ ht.choose_spec.1 ht.choose_spec.2.1 ht.choose_spec.2.2.1 htg r R D L J M rfl rfl rfl rfl
  (by dsimp[M];omega) (by dsimp[r,m];omega) (by dsimp[r,m];omega) kb rfl rS rfl rfl
  (λsl=>hs.choose (eI sl)) (hs.choose_spec.1.comp eI.injective)
  (λsl=>by simpa[show r/2-b-4=m' by dsimp[r,m];omega] using hs.choose_spec.2.1 (eI sl))
  (λ_ _ h=>hs.choose_spec.2.2 _ _ λhe=>h (eI.injective he))
  (eF (by simp[Qa.b])).symm (eF (by simp[Qa.b])).symm
section H
variable {G:Type}[Group G] {X:CX G}{n:ℕ}{hn:2<=n}
abbrev CD.d (_:CD X n hn) (a b:G):=X.qH a b
abbrev CD.B (_:CD X n hn) (a:G) (t:ℕ):=X.qD a t
abbrev CD.z (_:CD X n hn) (i:ℤ):=X.z i
abbrev CD.N (_:CD X n hn) (t:ℕ):=X.b t
lemma CD.Z (d:CD X n hn):d.z 0=1:=X.qdN
lemma CD.t (d:CD X n hn) (a b c:G):d.d a c<=d.d a b+d.d b c:=X.qJ a b c
lemma CD.l (d:CD X n hn) (g a b:G):d.d (g*a) (g*b)=d.d a b:=X.vm g a b
lemma CD.m (d:CD X n hn) (g a:G):d.d g (g*a)=d.d 1 a:=X.vj g a
lemma CD.c (d:CD X n hn) (a b:G):d.d a b=d.d b a:=X.qK a b
lemma CD.k (d:CD X n hn) (a b:G) (t:ℕ):b∈d.B a t↔ d.d a b<=t:=X.qO a b t
lemma CD.p (d:CD X n hn) (a:G){s t:ℕ}(h:s<=t):d.B a s⊆d.B a t:=X.jl a h
lemma CD.i (d:CD X n hn) (a b:G):d.d 1 (a⁻¹*b)=d.d a b:=X.jT a b
lemma CD.q (d:CD X n hn) (a:G):d.d a a=0:=X.vf a
lemma CD.w (d:CD X n hn) (i j:ℤ):d.d (d.z i) (d.z j)=(i-j).natAbs:=X.qcf i j
lemma CD.bl (d:CD X n hn) (g a b:G) (t:ℕ):g*b∈d.B (g*a) t↔ b∈d.B a t:=X.jZ g a b t
lemma CD.g (d:CD X n hn){v δ:G}{t:ℕ}(h:d.d 1 δ<=t):v*δ∈d.B v t:=by rwa[X.qO,X.vj]
lemma CD.S (d:CD X n hn) (g v h:G) (t:ℕ):h∈d.B (g*v) t↔ g⁻¹*h∈d.B v t:=by rw[X.qO,X.qO,<-X.vm g⁻¹];simp
lemma CD.rl (d:CD X n hn) (t:Fin 3):d.d 1 (d.z (ri t))<=3:=by rw[<-d.Z,d.w];simpa using r3 t
lemma CD.rj (d:CD X n hn){a b:Fin 3}(h:d.z (ri a)=d.z (ri b)):a=b:=r0 a b (by rw[<-d.w,h,d.q])
lemma CD.F (d:CD X n hn) (i:Fin d.K):12 < d.d 1 (d.f i)∧ d.d 1 (d.f i)<=d.b:=d.fd i
lemma CD.V (d:CD X n hn) (i j:Fin d.K) (h:i≠ j):3 < d.d (d.f i) (d.f j):=d.fs i j h
lemma CD.O (d:CD X n hn) (sl:Sl d.C d.kb d.M):4*d.b+4 < d.d 1 (d.o sl)∧ d.d 1 (d.o sl)<=d.r/2-d.b-4:=d.od sl
lemma CD.P (d:CD X n hn) (a b:Sl d.C d.kb d.M) (h:a≠ b):3 < d.d (d.o a) (d.o b):=d.os a b h
end H
section W
variable {G:Type}[Group G] {X:CX G}{n:ℕ}{hn:2<=n}(d:CD X n hn)
abbrev km:ℕ:=d.N (2*d.J)+1
abbrev B_ (d:CD X n hn):=Qd G (km d) n hn d.C
abbrev S_ (d:CD X n hn):=Sl d.C d.kb d.M
abbrev C_ (d:CD X n hn):=CC d.C d.K d.kb d.M
lemma j5:km d<=2^d.kb:=by rw[d.hkb];exact Nat.succ_le_of_lt (by rw[Nat.add_comm];exact Nat.lt_pow_succ_log_self (by omega) _)
lemma rg:80<=d.r:=by have:=d.hb;have:=d.rb;omega
lemma j7:d.r < d.R:=by rw[d.hR];have:=d.hC;have:=rg d;nlinarith
lemma DJ:d.D<=2*d.J:=by rw[d.hJ,d.hL];omega
lemma j6:2*(d.r/2)<=d.r:=Nat.mul_div_le d.r 2
def st (c:Fin d.C):G:=d.z (10*(c.val+1)*d.r)
def sp (j:Fin (2*d.C+3)) (t:Fin 3):G:=d.z (10*2^j.val+ri t)
def co:C_ d->G
 | .inl (.inl (j,t))=>sp d j t|.inl (.inr (c,t))=>st d c*d.z (ri t)
 | .inr (.inl (c,i))=>st d c*d.f i|.inr (.inr (c,sl))=>st d c*d.o sl
lemma qf (v:G) (c:Fin d.C) (sl:S_ d):v⁻¹*(v*st d c*d.o sl)=co d (.inr (.inr (c,sl))):=by simp[co];group
lemma qg (c:Fin d.C):d.d 1 (st d c)=10*(c.val+1)*d.r:=by rw[st,<-d.Z,d.w,show (0:ℤ)-10*((c.val:ℤ)+1)*d.r= -((10*(c.val+1)*d.r:ℕ):ℤ) by push_cast;ring,natAbs_neg,natAbs_natCast]
lemma dS (a b:Fin d.C):d.d (st d a) (st d b)=10*(a.val-b.val:ℤ).natAbs*d.r:=by rw[st,st,d.w,show 10*((a.val:ℤ)+1)*d.r-10*((b.val:ℤ)+1)*d.r=10*((a.val:ℤ)-b.val)*d.r by ring];simp[natAbs_mul]
lemma sL (j:Fin (2*d.C+3)) (t:Fin 3):d.d 1 (sp d j t)<=d.r:=by
 rw[sp,<-d.Z,d.w]
 have:(2:ℤ)^j.val<=(2:ℤ)^(2*d.C+2):=by exact_mod_cast qw (by omega:0 < 2) (show j.val<=2*d.C+2 by omega)
 have:(0:ℤ)<=(2:ℤ)^j.val:=by positivity
 have:10*(2:ℤ)^(2*d.C+2)+3<=d.r:=by exact_mod_cast d.rs
 have:=r3 t;omega
lemma qh (j1 j2:Fin (2*d.C+3)) (t1 t2:Fin 3):d.d (sp d j1 t1) (sp d j2 t2)=(10*(2^j1.val:ℤ)-10*2^j2.val+(ri t1-ri t2)).natAbs:=by rw[sp,sp,d.w];congr 1;ring
lemma sD (j:Fin (2*d.C+3)) (t1 t2:Fin 3):d.d (sp d j t1) (sp d j t2)=(ri t1-ri t2).natAbs:=by rw[qh];congr 1;ring
lemma sJ {j1 j2:Fin (2*d.C+3)}(hj:j1≠ j2) (t1 t2:Fin 3):3 < d.d (sp d j1 t1) (sp d j2 t2):=by
 rw[qh];have:=j8 t1 t2
 have hg:∀a b:ℕ,a < b->(10:ℤ)<=10*(2:ℤ)^b-10*(2:ℤ)^a:=λa b h=>by
  have h1:=qw (by omega:0 < 2) h;rw[pow_succ] at h1;have:(1:ℕ)<=2^a:=o2
  have:(10:ℤ)+10*(2:ℤ)^a<=10*(2:ℤ)^b:=by exact_mod_cast (show 10+10*2^a<=10*2^b by omega)
  linarith
 rcases lO (λh=>hj (Fin.ext h)) with h|h
 . have:=hg _ _ h;omega
 . have:=hg _ _ h;omega
lemma qi {j1 j2:Fin (2*d.C+3)}{t1 t2:Fin 3}(he:sp d j1 t1=sp d j2 t2):j1=j2∧ t1=t2:=by
 have hd:d.d (sp d j1 t1) (sp d j2 t2)=0:=by rw[he,d.q]
 by_cases hj:j1=j2
 . subst hj;exact⟨rfl,r0 t1 t2 (by rwa[sD] at hd)⟩
 . have:=sJ d hj t1 t2;omega
lemma q4 (t:Fin 3):d.d 1 (d.z (ri t))<=d.r/2:=lT (d.rl t) (by have:=rg d;omega)
lemma q5 (i:Fin d.K):d.d 1 (d.f i)<=d.r/2:=by have:=(d.F i).2;have:=d.rb;omega
lemma q3 (sl:S_ d):d.d 1 (d.o sl)<=d.r/2:=by have:=(d.O sl).2;omega
lemma q6 (j:Fin (2*d.C+3)) (t:Fin 3) (c:Fin d.C){δ:G}(hδ:d.d 1 δ<=d.r/2):d.r < d.d (sp d j t) (st d c*δ):=by
 have:=sL d j t;have h2:=d.t 1 (sp d j t) (st d c);have h3:=d.t (sp d j t) (st d c*δ) (st d c)
 rw[qg] at h2;rw[d.c (st d c*δ),d.m] at h3
 have:=rg d;have:=j6 d;have:10*d.r<=10*(c.val+1)*d.r:=by nlinarith
 omega
lemma q7 {c1 c2:Fin d.C}(hne:c1≠ c2){a b:G}(h1:d.d 1 a<=d.r/2) (h2:d.d 1 b<=d.r/2):d.r < d.d (st d c1*a) (st d c2*b):=by
 have:=dS d c1 c2;have:1<=(c1.val-c2.val:ℤ).natAbs:=by have:c1.val≠ c2.val:=λh=>hne (Fin.ext h);omega
 have h3:=d.t (st d c1) (st d c1*a) (st d c2);have h4:=d.t (st d c1*a) (st d c2*b) (st d c2)
 rw[d.m] at h3;rw[d.c (st d c2*b),d.m] at h4;have:=rg d;have:=j6 d;nlinarith
lemma q8 (t:Fin 3) (i:Fin d.K):3 < d.d (d.z (ri t)) (d.f i):=by have:=d.t 1 (d.z (ri t)) (d.f i);have:=d.rl t;have:=(d.F i).1;omega
lemma q9 (t:Fin 3) (sl:S_ d):3 < d.d (d.z (ri t)) (d.o sl):=by have:=d.t 1 (d.z (ri t)) (d.o sl);have:=d.rl t;have:=(d.O sl).1;have:=d.hb;omega
lemma qa (i:Fin d.K) (sl:S_ d):3 < d.d (d.f i) (d.o sl):=by have:=d.t 1 (d.f i) (d.o sl);have:=(d.F i).2;have:=(d.O sl).1;have:=d.hb;omega
lemma qb {c1 c2:Fin d.C}{a b:G}(h1:d.d 1 a<=d.r/2) (h2:d.d 1 b<=d.r/2) (he:st d c1*a=st d c2*b):c1=c2∧ a=b:=
 if hc:c1=c2 then by subst hc;exact⟨rfl,mL he⟩ else by have:=q7 d hc h1 h2;rw[he,d.q] at this;omega
lemma cL (p:C_ d):d.d 1 (co d p)<=d.R-4:=by
 have hr:=rg d;have hR:=d.hR;have:=j6 d;have hC:=d.hC
 have hs:∀c:Fin d.C,∀a,d.d 1 a<=d.r/2->d.d 1 (st d c*a)<=d.R-4:=λc a ha=>by
  have ht:=d.t 1 (st d c) (st d c*a);rw[d.m,qg] at ht;have:=c.isLt
  have:10*(c.val+1)*d.r<=10*d.C*d.r:=by nlinarith
  have:100*d.C*d.r+100*d.r=d.R:=by rw[hR];ring
  have:10*d.C*d.r+d.r+4<=d.R:=by nlinarith
  omega
 rcases p with (⟨j,t⟩|⟨c,t⟩)|(⟨c,i⟩|⟨c,sl⟩)
 . have:=sL d j t;have:100*d.r<=d.R:=by rw[hR];nlinarith
   dsimp[co];omega
 . exact hs c _ (q4 d t)
 . exact hs c _ (q5 d i)
 . exact hs c _ (q3 d sl)
lemma qc (v:G) (c:Fin d.C) (sl:S_ d):v*st d c*d.o sl∈d.B v d.R:=by rw[show v*st d c*d.o sl=v*co d (.inr (.inr (c,sl))) by simp[co];group];exact d.g (lT (cL d _) (by omega))
def iT (a b:G):Prop:=(∃j t1 t2,t1≠ t2∧ a=sp d j t1∧ b=sp d j t2)∨(∃c t1 t2,t1≠ t2∧ a=st d c*d.z (ri t1)∧ b=st d c*d.z (ri t2))
lemma j4 {p1 p2:C_ d}(hd:d.d (co d p1) (co d p2)<=3):p1=p2∨ iT d (co d p1) (co d p2):=by
 have hr:=rg d
 have hs:∀{j t c a},d.d (sp d j t) (st d c*a)<=3->d.d 1 a<=d.r/2->False:=λ{j t c _} h ha=>by have:=q6 d j t c ha;omega
 have hc:∀{c1 c2 a b},d.d (st d c1*a) (st d c2*b)<=3->d.d 1 a<=d.r/2->d.d 1 b<=d.r/2->c1=c2:=λh h1 h2=>by by_contra e;have:=q7 d e h1 h2;omega
 rcases p1 with (⟨j1,t1⟩|⟨c1,t1⟩)|(⟨c1,i1⟩|⟨c1,s1⟩)<;>rcases p2 with (⟨j2,t2⟩|⟨c2,t2⟩)|(⟨c2,i2⟩|⟨c2,s2⟩)<;>dsimp[co] at hd <;>
  first
  | (have:j1=j2:=by by_contra h;have:=sJ d h t1 t2;omega
     subst this;exact if ht:t1=t2 then Or.inl (by rw[ht]) else Or.inr (Or.inl ⟨j1,t1,t2,ht,rfl,rfl⟩))
  | exact (hs hd (by first|exact q4 d _|exact q5 d _|exact q3 d _)).elim
  | (rw[d.c] at hd;exact (hs hd (by first|exact q4 d _|exact q5 d _|exact q3 d _)).elim)
  | (have:=hc hd (by first|exact q4 d _|exact q5 d _|exact q3 d _) (by first|exact q4 d _|exact q5 d _|exact q3 d _);subst this;rw[d.l] at hd
     first
     | exact if ht:t1=t2 then Or.inl (by rw[ht]) else Or.inr (Or.inr ⟨c1,t1,t2,ht,rfl,rfl⟩)
     | exact if h:i1=i2 then Or.inl (by rw[h]) else by have:=d.V i1 i2 h;omega
     | exact if h:s1=s2 then Or.inl (by rw[h]) else by have:=d.P s1 s2 h;omega
     | (have:=q8 d t1 i2;omega)|(have:=q9 d t1 s2;omega)|(have:=qa d i1 s2;omega)
     | (rw[d.c] at hd;first|(have:=q8 d t2 i1;omega)|(have:=q9 d t2 s1;omega)|(have:=qa d i2 s1;omega)))
lemma qd:Injective (co d):=λp1 p2 h=>by
 have hd:d.d (co d p1) (co d p2)=0:=by rw[h,d.q]
 rcases j4 d (show d.d (co d p1) (co d p2)<=3 by omega) with e|(⟨_,_,_,ht,e1,e2⟩|⟨_,_,_,ht,e1,e2⟩)
 . exact e
 . rw[e1,e2,sD] at hd;exact (ht (r0 _ _ hd)).elim
 . rw[e1,e2,d.l,d.w] at hd;exact (ht (r0 _ _ hd)).elim
lemma qe {p1 p2:C_ d}(h1:1<=d.d (co d p1) (co d p2)) (h3:d.d (co d p1) (co d p2)<=3):iT d (co d p1) (co d p2):=
 (j4 d h3).resolve_left λe=>by rw[e,d.q] at h1;omega
noncomputable def eO (t:ℕ) (e:Fin (X.b t)≃{a:G // a∈X.qD 1 t}):Option G->ℕ
 | none=>0|some a=>if h:a∈X.qD 1 t then (e.symm ⟨a,h⟩).val+1 else 0
def dO (t:ℕ) (e:Fin (X.b t)≃{a:G // a∈X.qD 1 t}) (v:ℕ):Option G:=
 if v=0 then none else if h:v-1 < X.b t then some (e ⟨v-1,h⟩).val else none
lemma qq {t:ℕ}(ht:t<=2*d.J) (e:Fin (X.b t)≃{a:G // a∈X.qD 1 t}) (o:Option G):eO t e o < 2^d.kb:=by
 have:X.b t<=d.N (2*d.J):=X.qeD ht
 refine lL ?_ (j5 d)
 cases o with
 | none=>dsimp[eO,km];omega
 | some a=>
  dsimp[eO,km];split_ifs with h
  . have:=(e.symm ⟨a,h⟩).isLt;omega
  . omega
lemma qr {t lo:ℕ}(e:Fin (X.b t)≃{a:G // a∈X.qD 1 t}){o:Option G}(h:Qi X lo t o):dO t e (eO t e o)=o:=by
 cases o with
 | none=>rfl
 | some a=>
  have hm:a∈X.qD 1 t:=by rw[X.qO];exact (h a rfl).2
  simp[eO,hm,dO,(e.symm ⟨a,hm⟩).isLt]
noncomputable abbrev qm:=eO d.D d.eD
abbrev qn:=dO d.D d.eD
noncomputable abbrev qo:=eO d.L d.eL
abbrev qp:=dO d.L d.eL
def bC (_d:CD X n hn) (val pos:Bool):Fin n:=if val==pos then z1 hn else z0 hn
def bt:Fin 2->Track|⟨0,_⟩=>.upper|⟨1,_⟩=>.lower
noncomputable def eB (bd:B_ d) (c:Fin d.C) (tr:Track) (f:Fin 3) (k:Fin d.kb):Bool:=
 let ef:=match tr with|.upper=>bd.upper.exch c|.lower=>bd.lower.exch c
 tB (match f with|⟨0,_⟩=>ef.key.val|⟨1,_⟩=>ef.guess.val|⟨2,_⟩=>qo d ef.instr) k.val
noncomputable def hB (bd:B_ d) (w:Fin 2) (k:Fin d.kb):Bool:=
 tB (match w with|⟨0,_⟩=>qm d bd.jM|⟨1,_⟩=>qm d bd.jH) k.val
noncomputable def mB (bd:B_ d) (tr:Track) (f:Fin 3) (k:Fin d.kb):Bool:=
 let r:=match tr with|.upper=>bd.upper|.lower=>bd.lower
 tB (match f with|⟨0,_⟩=>qm d r.jk|⟨1,_⟩=>r.v7.val|⟨2,_⟩=>r.vy.val) k.val
noncomputable def sV (bd:B_ d) (c:Fin d.C):S_ d->Fin n
 | .inl (.inl (.inl _))=>z1 hn
 | .inl (.inl (.inr t))=>match t with|⟨0,_⟩=>bd.upper.cargo c|⟨1,_⟩=>bd.lower.cargo c
 | .inl (.inr (.inl b))=>bC d bd.isHead b
 | .inl (.inr (.inr (t,f,k,b)))=>bC d (eB d bd c (bt t) f k) b
 | .inr (.inl (w,k,b))=>if c.val=0 then bC d (hB d bd w k) b else z0 hn
 | .inr (.inr (.inl (t,f,k,b)))=>if c.val=0 then bC d (mB d bd (bt t) f k) b else z0 hn
 | .inr (.inr (.inr (t,_)))=>if c.val=0∧(match t with|⟨0,_⟩=>bd.upper.jx|⟨1,_⟩=>bd.lower.jx) then z1 hn else z0 hn
noncomputable def cV (bd:B_ d):C_ d->Fin n
 | .inl (.inl _)|.inl (.inr _)=>z1 hn|.inr (.inl (c,i))=>if tB c.val i.val then z1 hn else z0 hn|.inr (.inr (c,sl))=>sV d bd c sl
noncomputable def bE (bd:B_ d) (off:G):Fin n:=if h:∃p,off=co d p then cV d bd h.choose else z0 hn
lemma bK (bd:B_ d) (p:C_ d):bE d bd (co d p)=cV d bd p:=by
 have hx:∃q,co d p=co d q:=⟨p,rfl⟩;simp only[bE,hx,↓reduceDIte];exact cA (cV d bd) (qd d hx.choose_spec).symm
lemma bZ (bd:B_ d){off:G}(h:bE d bd off≠ z0 hn):∃p,off=co d p∧ cV d bd p≠ z0 hn:=by
 unfold bE at h;split_ifs at h with hx
 . exact⟨hx.choose,hx.choose_spec,h⟩
 . exact (h rfl).elim
noncomputable def rB (x:F G n) (u:G) (mk:Fin d.kb->Bool->S_ d):ℕ:=
 ∑k:Fin d.kb,if x (u*d.o (mk k true))=z1 hn then 2^k.val else 0
noncomputable def rM (x:F G n) (u:G) (mk:Fin d.kb->Bool->S_ d):Fin (km d):=
 let v:=rB d x u mk;if h:v < km d then ⟨v,h⟩ else ⟨0,Nat.succ_pos _⟩
noncomputable def dT (x:F G n) (u:G) (_c:Fin d.C):QB G (km d) n hn:=
 { isHead:=decide (x (u*d.o (sH true))=z1 hn)
   qbj:=⟨rM d x u λk b=>sE .upper 0 k b,rM d x u λk b=>sE .upper 1 k b,qp d (rB d x u λk b=>sE .upper 2 k b)⟩
   qcG:=⟨rM d x u λk b=>sE .lower 0 k b,rM d x u λk b=>sE .lower 1 k b,qp d (rB d x u λk b=>sE .lower 2 k b)⟩
   qca:=x (u*d.o (sC .upper)),qcd:=x (u*d.o (sC .lower))}
noncomputable def dR (x:F G n) (v:G) (tr:Track):Qp G (km d) n hn d.C:=
 let u0:=v*st d ⟨0,d.hC⟩
 { exch:=λc=>match tr with|.upper=>(dT d x (v*st d c) c).qbj|.lower=>(dT d x (v*st d c) c).qcG
   cargo:=λc=>x (v*st d c*d.o (sC tr)),jk:=qn d (rB d x u0 λk b=>q1 tr 0 k b)
   v7:=rM d x u0 λk b=>q1 tr 1 k b,vy:=rM d x u0 λk b=>q1 tr 2 k b
   jx:=decide (x (u0*d.o (q2 tr ⟨0,d.hM⟩))=z1 hn)}
noncomputable def dL (x:F G n) (v:G):B_ d:=
 let u0:=v*st d ⟨0,d.hC⟩
 { isHead:=decide (x (u0*d.o (sH true))=z1 hn)
   jM:=qn d (rB d x u0 λk b=>q0 0 k b),jH:=qn d (rB d x u0 λk b=>q0 1 k b)
   upper:=dR d x v .upper,lower:=dR d x v .lower}
lemma rC {x y:F G n}{u v:G}{mk:Fin d.kb->Bool->S_ d}(h:∀k,x (u*d.o (mk k true))=y (v*d.o (mk k true))):rB d x u mk=rB d y v mk:=
 sG rfl λk _=>by rw[h k]
lemma rV {x y:F G n}{u v:G}{mk:Fin d.kb->Bool->S_ d}(h:∀k,x (u*d.o (mk k true))=y (v*d.o (mk k true))):rM d x u mk=rM d y v mk:=by unfold rM;rw[rC d h]
lemma dC {x y:F G n}{u v:G}{c:Fin d.C}(h:∀sl,x (u*d.o sl)=y (v*d.o sl)):dT d x u c=dT d y v c:=by
 have hb:∀mk:Fin d.kb->Bool->S_ d,rB d x u mk=rB d y v mk:=λmk=>rC d λk=>h (mk k true)
 have hm:∀mk:Fin d.kb->Bool->S_ d,rM d x u mk=rM d y v mk:=λmk=>rV d λk=>h (mk k true)
 unfold dT;congr 1
 . exact ql (by rw[h (sH true)])
 . congr 1<;>[exact hm _;exact hm _;exact cA (qp d) (hb _)]
 . congr 1<;>[exact hm _;exact hm _;exact cA (qp d) (hb _)]
 . exact h _
 . exact h _
lemma dQ {x y:F G n}{u v:G}(hs:∀c sl,x (u*st d c*d.o sl)=y (v*st d c*d.o sl)):dL d x u=dL d y v:=by
 have hb:∀(c:Fin d.C) (mk:Fin d.kb->Bool->S_ d),rB d x (u*st d c) mk=rB d y (v*st d c) mk:=λc mk=>rC d λk=>hs c (mk k true)
 have hm:∀(c:Fin d.C) (mk:Fin d.kb->Bool->S_ d),rM d x (u*st d c) mk=rM d y (v*st d c) mk:=λc mk=>rV d λk=>hs c (mk k true)
 have hds:∀c,dT d x (u*st d c) c=dT d y (v*st d c) c:=λc=>dC d (hs c)
 have hr:∀tr,dR d x u tr=dR d y v tr:=λtr=>by
  dsimp[dR];congr 1
  . funext c;cases tr
    . exact cA QB.qbj (hds c)
    . exact cA QB.qcG (hds c)
  . funext c;exact hs c _
  . exact cA (qn d) (hb _ _)
  . exact hm _ _
  . exact hm _ _
  . exact ql (by rw[hs ⟨0,d.hC⟩ (q2 tr ⟨0,d.hM⟩)])
 dsimp[dL];congr 1
 . exact ql (by rw[hs ⟨0,d.hC⟩ (sH true)])
 . exact cA (qn d) (hb _ _)
 . exact cA (qn d) (hb _ _)
 . exact hr .upper
 . exact hr .lower
lemma rE (bd:B_ d) (v:G) (c:Fin d.C) (mk:Fin d.kb->Bool->S_ d) (val:ℕ) (hlt:val < 2^d.kb)
 (hmk:∀k,sV d bd c (mk k true)=bC d (tB val k.val) true):rB d (λg=>bE d bd (v⁻¹*g)) (v*st d c) mk=val:=by
 unfold rB;simp_rw[show ∀k:Fin d.kb,(if bE d bd (v⁻¹*(v*st d c*d.o (mk k true)))=z1 hn then 2^k.val else 0)=if tB val k.val then 2^k.val else 0 from λk=>by rw[qf,bK,cV,hmk k,bC];cases tB val k.val<;>simp[(zO hn).symm]]
 exact sB d.kb val hlt
lemma rN (bd:B_ d) (v:G) (c:Fin d.C) (mk:Fin d.kb->Bool->S_ d) (val:Fin (km d))
 (hmk:∀k,sV d bd c (mk k true)=bC d (tB val.val k.val) true):rM d (λg=>bE d bd (v⁻¹*g)) (v*st d c) mk=val:=by unfold rM;rw[rE d bd v c mk val.val (lL val.isLt (j5 d)) hmk];simp[val.isLt]
lemma dV (val:Bool){inst:Decidable (bC d val true=z1 hn)}: @decide (bC d val true=z1 hn) inst=val:=by cases val<;>simp[bC,(zO hn).symm]
lemma dE (bd:B_ d) (hbd:bd.Valid X d.D d.L) (v:G) (c:Fin d.C):
 dT d (λg=>bE d bd (v⁻¹*g)) (v*st d c) c=⟨bd.isHead,bd.upper.exch c,bd.lower.exch c,bd.upper.cargo c,bd.lower.cargo c⟩:=by
 have he:∀sl,bE d bd (v⁻¹*(v*st d c*d.o sl))=sV d bd c sl:=λsl=>by rw[qf,bK];rfl
 have eX:∀(t:Track) (e:Qz G (km d)),e=(match t with|.upper=>bd.upper.exch c|.lower=>bd.lower.exch c)->Qi X 0 d.L e.instr->
   (⟨rM d (λg=>bE d bd (v⁻¹*g)) (v*st d c) (λk b=>sE t 0 k b),rM d (λg=>bE d bd (v⁻¹*g)) (v*st d c) (λk b=>sE t 1 k b),
     qp d (rB d (λg=>bE d bd (v⁻¹*g)) (v*st d c) (λk b=>sE t 2 k b))⟩:Qz G (km d))=e:=λt e h ho=>by
  cases e with|mk k g i=>
   congr 1
   . exact rN d bd v c _ k λj=>by cases t<;>(dsimp[sV,sE,t2,bt,eB] at h ⊢;rw[<-h])
   . exact rN d bd v c _ g λj=>by cases t<;>(dsimp[sV,sE,t2,bt,eB] at h ⊢;rw[<-h])
   . rw[rE d bd v c _ (qo d i) (qq d (by rw[d.hJ];omega) d.eL i) λj=>by cases t<;>(dsimp[sV,sE,t2,bt,eB] at h ⊢;rw[<-h])];exact qr d.eL ho
 dsimp[dT];congr 1
 . simp only[he,sV];exact dV d bd.isHead
 . exact eX .upper _ rfl (hbd.2.2.2.2.1 c)
 . exact eX .lower _ rfl (hbd.2.2.2.2.2 c)
 . simp only[he,sV]
 . simp only[he,sV]
lemma dG (bd:B_ d) (hbd:bd.Valid X d.D d.L) (v:G):dL d (λg=>bE d bd (v⁻¹*g)) v=bd:=by
 have he:∀sl,bE d bd (v⁻¹*(v*st d ⟨0,d.hC⟩*d.o sl))=sV d bd ⟨0,d.hC⟩ sl:=λsl=>by rw[qf,bK];rfl
 have hr:∀(tr:Track) (r:Qp G (km d) n hn d.C),r=(match tr with|.upper=>bd.upper|.lower=>bd.lower)->Qi X (d.D/2) d.D r.jk->dR d (λg=>bE d bd (v⁻¹*g)) v tr=r:=λtr r h ho=>by
  cases r with|mk e cg mo mk mg sf=>
   dsimp[dR];congr 1
   . funext c;rw[dE d bd hbd v c];cases tr<;>simp[<-h]
   . funext c;rw[qf,bK];cases tr<;>simp[cV,sV,<-h]
   . rw[rE d bd v ⟨0,d.hC⟩ _ (qm d mo) (qq d (DJ d) d.eD mo) (by cases tr<;>simp[sV,bt,mB,<-h])];exact qr d.eD ho
   . exact rN d bd v ⟨0,d.hC⟩ _ mk (by cases tr<;>simp[sV,bt,mB,<-h])
   . exact rN d bd v ⟨0,d.hC⟩ _ mg (by cases tr<;>simp[sV,bt,mB,<-h])
   . cases tr<;>(simp only[he,sV,<-h,true_and];cases sf<;>simp[(zO hn).symm])
 cases bd with|mk ih pr fw up lo=>
  let b0:B_ d:=⟨ih,pr,fw,up,lo⟩;dsimp[dL];congr 1
  . simp only[he,sV];exact dV d ih
  . rw[rE d b0 v ⟨0,d.hC⟩ _ (qm d pr) (qq d (DJ d) d.eD pr) (by simp[sV,hB,b0])];exact qr d.eD hbd.1
  . rw[rE d b0 v ⟨0,d.hC⟩ _ (qm d fw) (qq d (DJ d) d.eD fw) (by simp[sV,hB,b0])];exact qr d.eD hbd.2.1
  . exact hr .upper _ rfl hbd.2.2.1
  . exact hr .lower _ rfl hbd.2.2.2.1
lemma dK {x:F G n}{v:G}{bd:B_ d}(he:∀g∈d.B v d.R,x g=bE d bd (v⁻¹*g)) (hb:bd.Valid X d.D d.L):dL d x v=bd:=by exact (dQ d (x:=x) (y:=λg=>bE d bd (v⁻¹*g)) (u:=v) (v:=v) λc sl=>he _ (qc d v c sl)).trans (dG d bd hb v)
def iS (x:F G n) (w:G):Prop:=∀j:Fin (2*d.C+3),∀t:Fin 3,x (w*sp d j t)=z1 hn
def rn (x:F G n) (w:G) (c:Fin d.C):Prop:=
 (∀t:Fin 3,x (w*d.z (ri t))=z1 hn)∧(∀i:Fin d.K,x (w*d.f i)=if tB c.val i.val then z1 hn else z0 hn)∧
 (∀g∈d.B w d.b,(∀t:Fin 3,g≠ w*d.z (ri t))->(∀i:Fin d.K,g≠ w*d.f i)->x g=z0 hn)
def iN (x:F G n) (u:G) (c:Fin d.C):Prop:=
 rn d x u c∧(∀w∈d.B u (2*d.r),∀c',rn d x w c'->¬((w≠ u∧ c'=c)∨ d.tr c c'))∧
 (∀i:Fin (d.C+1),x (u*d.o (sM i))=z1 hn)∧
 (∀g∈d.B u (d.r/2),3*d.b < d.d u g->(¬∃sl,g=u*d.o sl)->x g=z0 hn)
def iF (x:F G n) (v:G):Prop:=
 (∃bd:B_ d,bd.Valid X d.D d.L∧∀g∈d.B v d.R,x g=bE d bd (v⁻¹*g))∧
 (∀g∈d.B v (20*d.R),∀h∈d.B v (20*d.R),1<=d.d g h->d.d g h<=3->x g≠ z0 hn->x h≠ z0 hn->iT d (v⁻¹*g) (v⁻¹*h))
noncomputable def wb (x:F G n) (v:G) (bd:B_ d):F G n:=λg=>if g∈d.B v d.R then bE d bd (v⁻¹*g) else x g
noncomputable def iH (x:F G n) (w p:G):F G n:=wb d x w (vU G (km d) n hn d.C (some p))
noncomputable def dH (x:F G n) (w:G):F G n:=λg=>if g∈d.B w d.R then z0 hn else x g
lemma nC {x y:F G n}{w:G}{c:Fin d.C}(h:∀g∈d.B w d.b,x g=y g):rn d x w c↔ rn d y w c:=by
 have hz:∀t,x (w*d.z (ri t))=y (w*d.z (ri t)):=λt=>h _ (d.g (lT (d.rl t) (by have:=d.hb;omega)))
 have hc:∀i,x (w*d.f i)=y (w*d.f i):=λi=>h _ (d.g (d.F i).2)
 exact⟨λ⟨a,b,e⟩=>⟨λt=>(hz t).symm.trans (a t),λi=>(hc i).symm.trans (b i),λg hg ht hi=>(h g hg).symm.trans (e g hg ht hi)⟩,
  λ⟨a,b,e⟩=>⟨λt=>(hz t).trans (a t),λi=>(hc i).trans (b i),λg hg ht hi=>(h g hg).trans (e g hg ht hi)⟩⟩
lemma nU {x:F G n}{w:G}{c1 c2:Fin d.C}(h1:rn d x w c1) (h2:rn d x w c2):c1=c2:=by
 apply Fin.ext;apply Nat.eq_of_testBit_eq;intro i;by_cases hi:i < d.K
 . have h:=(h1.2.1 ⟨i,hi⟩).symm.trans (h2.2.1 ⟨i,hi⟩);cases b1:tB c1.val i<;>cases b2:tB c2.val i<;>simp[b1,b2] at h ⊢
 . have hl:∀c:Fin d.C,c.val < 2^i:=λc=>lL (by simpa[d.Ce] using c.isLt) (qw (by omega) (by omega))
   rw[Nat.testBit_lt_two_pow (hl c1),Nat.testBit_lt_two_pow (hl c2)]
lemma nS {x:F G n}{u v:G}{c1 c2:Fin d.C}(hu:rn d x u c1) (hv:rn d x v c2) (hne:u≠ v):d.b-4 < d.d u v:=by
 by_contra hle;push Not at hle
 have hm:∀t:Fin 3,v*d.z (ri t)∈d.B u d.b:=λt=>by rw[d.k];have:=d.t u v (v*d.z (ri t));rw[d.m] at this;have:=d.rl t;have:=d.hb;omega
 have hi3:∀t:Fin 3,∃s:Fin 3,v*d.z (ri t)=u*d.z (ri s):=λt=>by
  by_contra hn';push Not at hn'
  exact zO hn <| (hv.1 t).symm.trans <| hu.2.2 _ (hm t) hn' λi he=>by
   let t':Fin 3:=if t=0 then 1 else 0;have ht:t≠ t':=by by_cases h:t=0<;>simp[t',h]
   have h3:d.d (v*d.z (ri t)) (v*d.z (ri t'))<=3:=by rw[d.l];exact by rw[d.w];exact j8 t t'
   exact zO hn <| (hv.1 t').symm.trans <| hu.2.2 _ (hm t') (λs h2=>by rw[he,h2,d.l,d.c] at h3;have:=q8 d s i;omega)
    (λj h2=>by rw[he,h2,d.l] at h3;have:=d.V i j (λh=>ht (d.rj (mL (he.trans (h ▸ h2.symm)))));omega)
 obtain⟨s0,h0⟩:=hi3 0;obtain⟨s1,h1⟩:=hi3 1;obtain⟨s2,h2⟩:=hi3 2
 have d1:d.d (u*d.z (ri s0)) (u*d.z (ri s1))=1:=by rw[<-h0,<-h1,d.l,d.w];simp[ri]
 have d2:d.d (u*d.z (ri s0)) (u*d.z (ri s2))=3:=by rw[<-h0,<-h2,d.l,d.w];simp[ri]
 rw[d.l,d.w] at d1 d2;have s0_:=jc s0 s1 s2 d1 d2;subst s0_;simp[ri,d.Z] at h0;exact hne h0.symm
lemma cR (x:F G n) (k:G):#((d.B k d.b).filter λw=>@decide (∃c,rn d x w c) cp)<=1+d.N d.b/(d.b/4):=by
 let S:=(d.B k d.b).filter λw=>∃c,rn d x w c
 rw[qk]
 let q:=d.b/4;have hq:0 < q:=by have:=d.hb;dsimp[q];omega
 let nr:=S.filter λw=>d.d w k < q;let fr:=S.filter λw=>q<=d.d w k
 have hn1:#nr<=1:=card_le_one.2 λw1 h1 w2 h2=>by
  by_contra hne;obtain⟨_,r1⟩:=(mF.1 (mF.1 h1).1).2;obtain⟨_,r2⟩:=(mF.1 (mF.1 h2).1).2
  have:=nS d r1 r2 hne;have:=d.t w1 k w2;rw[d.c k w2] at this;have:=(mF.1 h1).2;have:=(mF.1 h2).2;have:=d.hb;dsimp[q] at*;omega
 have px:∀w∈fr,∃p:Fin q->G,Injective p∧∀i:Fin q,d.d w (p i)=i.val∧ d.d (p i) k=d.d w k-i.val:=λw hw=>eP X w k q (mF.1 hw).2
 let P (w:G):Finset G:=if hw:w∈fr then univ.image (px w hw).choose else ∅
 have hf:#fr*q<=d.N d.b:=calc
  _=∑w∈fr,#(P w):=by rw[sG rfl λw hw=>by simp only[P,hw,↓reduceDIte];rw[qy _ (px w hw).choose_spec.1,card_fin],sK,sQ]
  _=#(fr.biUnion P):=(card_biUnion λw1 hw1 w2 hw2 hne=>dJ.2 λg g1 g2=>by
   have h1:=mem_coe.1 hw1;have h2:=mem_coe.1 hw2;simp only[P,h1,h2,↓reduceDIte,mI,mU,true_and] at g1 g2
   obtain⟨i1,rfl⟩:=g1;obtain⟨i2,he⟩:=g2;have d1:=((px w1 h1).choose_spec.2 i1).1;have d2:=((px w2 h2).choose_spec.2 i2).1;rw[he] at d2
   obtain⟨_,r1⟩:=(mF.1 (mF.1 h1).1).2;obtain⟨_,r2⟩:=(mF.1 (mF.1 h2).1).2
   have:=nS d r1 r2 hne;have ht:=d.t w1 ((px w1 h1).choose i1) w2;rw[d.c _ w2] at ht
   have:d.d w1 w2<=i1.val+i2.val:=(d.c w1 w2).le.trans (ht.trans (by rw[d1,d.c _ w2,d2]))
   have:=i1.isLt;have:=i2.isLt;have:=d.hb;have:q=d.b/4:=rfl;omega).symm
  _<=#(d.B k d.b):=cE λg hg=>by
   obtain⟨w,hw,hg⟩:=mem_biUnion.1 hg;simp only[P,hw,↓reduceDIte,mI,mU,true_and] at hg;obtain⟨i,rfl⟩:=hg;have:=((px w hw).choose_spec.2 i).2;have:=(mF.1 (mF.1 hw).1).1;rw[d.k,d.c] at this ⊢;omega
  _=d.N d.b:=X.qbo k d.b
 exact (cE (s:=S) (t:=nr∪fr) λw hw=>by simp only[mem_union,nr,fr,mF];exact (lt_or_ge (d.d w k) q).imp (⟨hw,·⟩) (⟨hw,·⟩)).trans ((card_union_le _ _).trans (aL hn1 ((Nat.le_div_iff_mul_le hq).2 hf)))
lemma qs {x y:F G n}{u:G}{c:Fin d.C}(sL_:∀sl,x (u*d.o sl)=y (u*d.o sl))
 (hx:∀g∈d.B u (d.r/2),3*d.b < d.d u g->(¬∃sl,g=u*d.o sl)->x g=y g)
 (hr:∀w∈d.B u (2*d.r),∀c',(c'=c∨ d.tr c c')->(rn d x w c'↔ rn d y w c')):iN d x u c↔ iN d y u c:=by
 simp only[iN,hr u (X.vr u _) c (Or.inl rfl),sL_]
 exact⟨λ⟨a1,a2,a3,a4⟩=>⟨a1,λw hw c' h r=>a2 w hw c' ((hr w hw c' (r.imp And.right id)).2 h) r,a3,λg hg ht hn'=>(hx g hg ht hn').symm.trans (a4 g hg ht hn')⟩,
  λ⟨a1,a2,a3,a4⟩=>⟨a1,λw hw c' h r=>a2 w hw c' ((hr w hw c' (r.imp And.right id)).1 h) r,a3,λg hg ht hn'=>(hx g hg ht hn').trans (a4 g hg ht hn')⟩⟩
lemma qt {x y:F G n}{v:G}(hxy:∀g∈d.B v (20*d.R),x g=y g):iF d x v↔ iF d y v:=by
 have hR:=λg hg=>hxy g (d.p v (qz d.R (by omega)) hg)
 exact⟨λ⟨⟨b,hb,he⟩,hg⟩=>⟨⟨b,hb,λg hg'=>(hR g hg').symm.trans (he g hg')⟩,λg hg' h hh' h1 h3 l1 l2=>hg g hg' h hh' h1 h3 (by rwa[hxy g hg']) (by rwa[hxy h hh'])⟩,
  λ⟨⟨b,hb,he⟩,hg⟩=>⟨⟨b,hb,λg hg'=>(hR g hg').trans (he g hg')⟩,λg hg' h hh' h1 h3 l1 l2=>hg g hg' h hh' h1 h3 (by rwa[<-hxy g hg']) (by rwa[<-hxy h hh'])⟩⟩
lemma tM {x:F G n}{v:G}(hv:iF d x v) (p:Fin 3->G) (hm:∀t,p t∈d.B v (20*d.R)) (hl:∀t,x (p t)≠ z0 hn)
 (h01:d.d (p 0) (p 1)=1) (h12:d.d (p 1) (p 2)=2) (h02:d.d (p 0) (p 2)=3):(∃k,p 0=v*sp d k 0)∨(∃c,p 0=v*st d c):=by
 have hp:∀a b:Fin 3,a≠ b->iT d (v⁻¹*p a) (v⁻¹*p b):=λa b hne=>by
  have hlt:∀u w:Fin 3,u < w->1<=d.d (p u) (p w)∧ d.d (p u) (p w)<=3:=λu w hw=>by
   match u,w with
   |⟨0,_⟩,⟨1,_⟩=>change 1<=d.d (p 0) (p 1)∧ d.d (p 0) (p 1)<=3;omega
   |⟨0,_⟩,⟨2,_⟩=>change 1<=d.d (p 0) (p 2)∧ d.d (p 0) (p 2)<=3;omega
   |⟨1,_⟩,⟨2,_⟩=>change 1<=d.d (p 1) (p 2)∧ d.d (p 1) (p 2)<=3;omega
   |⟨0,_⟩,⟨0,_⟩|⟨1,_⟩,⟨0,_⟩|⟨1,_⟩,⟨1,_⟩|⟨2,_⟩,⟨0,_⟩|⟨2,_⟩,⟨1,_⟩|⟨2,_⟩,⟨2,_⟩=>simp at hw
  have t3:=(lO hne).elim (hlt a b) λh=>by rw[d.c];exact hlt b a h
  exact hv.2 _ (hm a) _ (hm b) t3.1 t3.2 (hl a) (hl b)
 rcases hp 0 1 (by decide) with ⟨k,t0,t1,_,ha,hb⟩|⟨c,t0,t1,_,ha,hb⟩
 . left;refine⟨k,?_⟩
   obtain⟨t2,hc⟩:∃t2,p 2=v*sp d k t2:=by
    rcases hp 0 2 (by decide) with ⟨k',_,t2,_,ha',hc'⟩|⟨c',t0',_,_,ha',_⟩
    . exact⟨t2,iE ((qi d (ha.symm.trans ha')).1 ▸ hc')⟩
    . have:=q6 d k t0 c' (q4 d t0');rw[ha.symm.trans ha',d.q] at this;omega
   have h0:=iE ha;have h1:=iE hb
   rw[h0,h1,d.l,sD] at h01;rw[h1,hc,d.l,sD] at h12;rw[h0,hc,d.l,sD] at h02;exact (jd t0 t1 t2 h01 h12 h02).1 ▸ h0
 . right;refine⟨c,?_⟩
   obtain⟨t2,hc⟩:∃t2,p 2=v*(st d c*d.z (ri t2)):=by
    rcases hp 0 2 (by decide) with ⟨k',t0',_,_,ha',_⟩|⟨c',t0',t2,_,ha',hc'⟩
    . have:=q6 d k' t0' c (q4 d t0);rw[ha'.symm.trans ha,d.q] at this;omega
    . exact⟨t2,iE ((qb d (q4 d t0) (q4 d t0') (ha.symm.trans ha')).1 ▸ hc')⟩
   have h0:=iE ha;have h1:=iE hb
   rw[h0,h1,d.l,d.l,d.w] at h01;rw[h1,hc,d.l,d.l,d.w] at h12
   rw[h0,hc,d.l,d.l,d.w] at h02;rw[(jd t0 t1 t2 h01 h12 h02).1] at h0;simpa[ri,d.Z] using h0
lemma rT {x:F G n}{v w:G}(hv:iF d x v) (hm:∀t:Fin 3,w*d.z (ri t)∈d.B v (20*d.R)) (hl:∀t:Fin 3,x (w*d.z (ri t))≠ z0 hn):(∃k,w=v*sp d k 0)∨(∃c,w=v*st d c):=by simpa[ri,d.Z] using tM d hv (λt=>w*d.z (ri t)) hm hl (by rw[d.l,d.w];simp[ri]) (by rw[d.l,d.w];simp[ri]) (by rw[d.l,d.w];simp[ri])
lemma sR {x y:F G n}{v w:G}{rad erad:ℕ}(hv:iF d x v) (hw:w∈d.B v rad) (hrad:rad+d.r<=erad) (herad:erad<=20*d.R)
 (he:#((d.B v erad).filter λg=>@decide (x g≠ y g) cp)<=d.C) (hs:iS d y w):w=v:=by
 have hme:∀j t,w*sp d j t∈d.B v erad:=λj t=>by rw[d.k] at hw ⊢;have:=d.t v w (w*sp d j t);rw[d.m] at this;have:=sL d j t;omega
 let df:=(d.B v erad).filter λg=>x g≠ y g
 let gJ:=univ.filter λj:Fin (2*d.C+3)=>∀t:Fin 3,x (w*sp d j t)=y (w*sp d j t)
 have hbd:#(univ \ gJ)<=d.C:=(cE (t:=df.image λg=>if h:∃j t,g=w*sp d j t then h.choose else ⟨0,by omega⟩) λj hj=>by
  simp only[mS,mU,true_and,gJ,mF,not_forall] at hj;obtain⟨t,hn'⟩:=hj;exact mI.2 ⟨w*sp d j t,by simp[df,hme j t,hn'],by have hx:∃j' t',w*sp d j t=w*sp d j' t':=⟨j,t,rfl⟩;simp only[hx,↓reduceDIte];exact (qi d (mL hx.choose_spec.choose_spec)).1.symm⟩).trans (card_image_le.trans (by simpa[df] using he))
 have hgJ:d.C+3<=#gJ:=by have:=qj gJ;rw[FC] at this;omega
 have hm:∀j∈gJ,(∃k,w*sp d j 0=v*sp d k 0)∨(∃c,w*sp d j 0=v*st d c):=λj hj=>
  tM d hv (λt=>w*sp d j t) (λt=>d.p v herad (hme j t)) (λt=>by rw[(mF.1 hj).2 t,hs j t];exact zO hn) (by rw[d.l,sD];simp[ri]) (by rw[d.l,sD];simp[ri]) (by rw[d.l,sD];simp[ri])
 let sH:=gJ.filter λj=>∃c:Fin d.C,w*sp d j 0=v*st d c
 have hsH:#sH<=d.C:=by
  let f (j:Fin (2*d.C+3)):Fin d.C:=if h:∃c,w*sp d j 0=v*st d c then h.choose else ⟨0,d.hC⟩
  have hi:Set.InjOn f (sH:Set _):=λj1 h1 j2 h2 eq=>by
   have e1:=(mF.1 h1).2;have e2:=(mF.1 h2).2;dsimp[f] at eq;simp only[e1,e2,↓reduceDIte] at eq
   exact (qi d (mL (e1.choose_spec.trans (eq ▸ e2.choose_spec.symm)))).1
  rw[<-card_image_of_injOn hi];exact (cE (subset_univ _)).trans (by simp)
 let sh:=gJ \ sH
 have hsh:3<=#sh:=by have:=qv (filter_subset (λj=>∃c:Fin d.C,w*sp d j 0=v*st d c) gJ);change #sh+#sH=#gJ at this;omega
 obtain⟨j1,h1⟩:=card_pos.1 (by omega:0 < #sh)
 obtain⟨j2,h2⟩:=card_pos.1 (by have:=qx h1;omega:0 < #(sh.erase j1))
 obtain⟨j3,h3⟩:=card_pos.1 (by have:=qx h1;have:=qx h2;omega:0 < #((sh.erase j1).erase j2))
 simp only[mem_erase] at h2 h3;have hk:∀j∈sh,∃k,w*sp d j 0=v*sp d k 0:=λj hj=>(hm j (mS.1 hj).1).resolve_right λhc=>(mS.1 hj).2 (mF.2 ⟨(mS.1 hj).1,hc⟩)
 obtain⟨k1,hk1⟩:=hk j1 h1;obtain⟨k2,hk2⟩:=hk j2 h2.2;obtain⟨k3,hk3⟩:=hk j3 h3.2.2
 have hd:∀{ja jb ka kb:Fin (2*d.C+3)},w*sp d ja 0=v*sp d ka 0->w*sp d jb 0=v*sp d kb 0->ja≠ jb->(ja.val=ka.val∧ jb.val=kb.val)∨(ja.val=kb.val∧ jb.val=ka.val):=λhka hkb hab=>by
  have h:=congrArg₂ d.d hka hkb;rw[d.l,d.l,qh,qh] at h
  have hn':∀a b:ℕ,(10*(2^a:ℤ)-10*2^b+(ri 0-ri 0)).natAbs=10*((2^a:ℤ)-2^b).natAbs:=λa b=>by rw[show 10*(2^a:ℤ)-10*2^b+(ri 0-ri 0)=10*((2^a:ℤ)-2^b) by simp[ri];ring];simp[natAbs_mul]
  rw[hn',hn'] at h;exact pA (λe=>hab (Fin.ext e)) (λe=>hab (qi d (mL (hka.trans (by rw[Fin.ext e];exact hkb.symm)))).1) (by omega)
 have hj:j1=k1:=Fin.ext <| by
  rcases hd hk1 hk2 h2.1.symm with ⟨e,_⟩|⟨e,_⟩
  . exact e
  . rcases hd hk1 hk3 h3.2.1.symm with ⟨e2,_⟩|⟨e2,_⟩
    . exact e2
    . exact (h3.1.symm (qi d (mL (hk2.trans (by rw[Fin.ext (e.symm.trans e2)];exact hk3.symm)))).1).elim
 rw[hj] at hk1;exact mul_right_cancel hk1
lemma wP {x:F G n}{v:G}{bd:B_ d}(hv:iF d x v){g h:G}(h1:1<=d.d g h) (h3:d.d g h<=3):(wb d x v bd g≠ z0 hn∧ wb d x v bd h≠ z0 hn)↔(x g≠ z0 hn∧ x h≠ z0 hn):=by
 obtain⟨⟨b0,_,hb0⟩,_⟩:=hv
 have hm:∀a b bd',1<=d.d a b->d.d a b<=3->bE d bd' (v⁻¹*a)≠ z0 hn->b∈d.B v d.R:=λa b bd' _ _ ha=>by
  obtain⟨p,hp,_⟩:=bZ d bd' ha;have:=cL d p;rw[<-hp,d.i] at this;rw[d.k];have:=d.t v a b;have:=j7 d;have:=rg d;omega
 have ht:∀a b b1 b2,1<=d.d a b->d.d a b<=3->bE d b1 a≠ z0 hn->bE d b1 b≠ z0 hn->bE d b2 a≠ z0 hn∧ bE d b2 b≠ z0 hn:=λa b b1 b2 d1 d3 ha hb=>by
  obtain⟨_,rfl,_⟩:=bZ d b1 ha;obtain⟨_,rfl,_⟩:=bZ d b1 hb;rcases qe d d1 d3 with ⟨j,t1,t2,_,e1,e2⟩|⟨c,t1,t2,_,e1,e2⟩
  . rw[e1,e2,show sp d j t1=co d (.inl (.inl (j,t1))) from rfl,show sp d j t2=co d (.inl (.inl (j,t2))) from rfl,bK,bK];exact⟨zO hn,zO hn⟩
  . rw[e1,e2,show st d c*_=co d (.inl (.inr (c,t1))) from rfl,show st d c*_=co d (.inl (.inr (c,t2))) from rfl,bK,bK];exact⟨zO hn,zO hn⟩
 by_cases hg:g∈d.B v d.R<;>by_cases hh:h∈d.B v d.R
 . simp only[wb,hg,hh,↓reduceIte,hb0 g hg,hb0 h hh];exact⟨λ⟨a,b⟩=>ht _ _ bd b0 (by rwa[d.l]) (by rwa[d.l]) a b,λ⟨a,b⟩=>ht _ _ b0 bd (by rwa[d.l]) (by rwa[d.l]) a b⟩
 . simp only[wb,hg,hh,↓reduceIte,hb0 g hg];exact⟨λ⟨a,_⟩=>(hh (hm g h bd h1 h3 a)).elim,λ⟨a,_⟩=>(hh (hm g h b0 h1 h3 a)).elim⟩
 . simp only[wb,hg,hh,↓reduceIte,hb0 h hh];exact⟨λ⟨_,b⟩=>(hg (hm h g bd (by rwa[d.c]) (by rwa[d.c]) b)).elim,λ⟨_,b⟩=>(hg (hm h g b0 (by rwa[d.c]) (by rwa[d.c]) b)).elim⟩
 . simp[wb,hg,hh]
lemma wS {x:F G n}{v:G}{bd:B_ d}(hv:iF d x v){g:G}(hne:wb d x v bd g≠ x g):∃c sl,g=v*co d (.inr (.inr (c,sl))):=by
 obtain⟨⟨b0,_,hb0⟩,_⟩:=hv
 by_cases hg:g∈d.B v d.R
 . simp only[wb,hg,↓reduceIte,hb0 g hg] at hne;by_cases hx:∃p,v⁻¹*g=co d p
   . obtain⟨p,hp⟩:=hx;rw[hp,bK,bK] at hne;rcases p with (_|_)|(_|⟨c,sl⟩)<;>first|exact (hne rfl).elim|exact⟨c,sl,iE hp⟩
   . simp only[bE,hx,↓reduceDIte] at hne;exact (hne rfl).elim
 . simp[wb,hg] at hne
lemma wF {x:F G n}{v:G}{bd:B_ d}(hv:iF d x v) (hbd:bd.Valid X d.D d.L):iF d (wb d x v bd) v:=
 ⟨⟨bd,hbd,λg hg=>by simp[wb,hg]⟩,λg hg h hh h1 h3 l1 l2=>hv.2 g hg h hh h1 h3 ((wP d hv h1 h3).1 ⟨l1,l2⟩).1 ((wP d hv h1 h3).1 ⟨l1,l2⟩).2⟩
lemma wR {x:F G n}{v:G}{bd:B_ d}(hv:iF d x v) (hbd:bd.Valid X d.D d.L) (w:G) (c:Fin d.C):rn d (wb d x v bd) w c↔ rn d x w c:=by
 have hno:∀z,iF d z v->rn d z w c->∀c' sl,v*co d (.inr (.inr (c',sl)))∉d.B w d.b:=λz hz hr c' sl hm=>by
  have hm2:∀t:Fin 3,w*d.z (ri t)∈d.B v (20*d.R):=λt=>by
   rw[d.k] at hm ⊢;have:=d.t v (v*co d (.inr (.inr (c',sl)))) w;have:=d.t v w (w*d.z (ri t));rw[d.m] at*;rw[d.c (v*co d (.inr (.inr (c',sl)))) w] at*;have:=cL d (.inr (.inr (c',sl)));have:=q4 d t;have:=d.rb;have:=j7 d;omega
  have hdw:d.d (v⁻¹*w) (co d (.inr (.inr (c',sl))))<=d.b:=by rw[d.k,d.c] at hm;rwa[<-d.l v,show v*(v⁻¹*w)=w by group,d.c]
  rcases rT d hz hm2 (λt=>by rw[hr.1 t];exact zO hn) with ⟨k,rfl⟩|⟨c2,rfl⟩
  . have:d.d (sp d k 0) (st d c'*d.o sl)<=d.b:=by simpa[co,mA] using hdw
    have:=q6 d k 0 c' (q3 d sl);have:=d.rb;omega
  . have:d.d (st d c2*d.z (ri 0)) (st d c'*d.o sl)<=d.b:=by simpa[ri,d.Z,co,mA] using hdw
    by_cases hcc:c2=c'
    . subst hcc;rw[d.l] at this;have:=d.t 1 (d.z (ri 0)) (d.o sl);have:=d.rl 0;have:=(d.O sl).1;have:=d.hb;omega
    . have:=q7 d hcc (q4 d 0) (q3 d sl);have:=d.rb;omega
 have hw:=wF d hv hbd
 exact⟨λhy=>(nC d λg hg=>by by_contra hn';obtain⟨c',sl,he⟩:=wS d hv hn';exact hno _ hw hy c' sl (he ▸ hg)).1 hy,
  λhx=>(nC d λg hg=>by by_contra hn';obtain⟨c',sl,he⟩:=wS d hv hn';exact hno _ hv hx c' sl (he ▸ hg)).2 hx⟩
lemma wD {x:F G n}{v:G}{bd:B_ d}(hv:iF d x v) (u:G):iS d (wb d x v bd) u↔ iS d x u:=by
 have hd:∀(x1 x2:F G n) (b1 b2:B_ d),(∀g∈d.B v d.R,x1 g=bE d b1 (v⁻¹*g))->
   (∀g∈d.B v d.R,x2 g=bE d b2 (v⁻¹*g))->(∀g,g∉d.B v d.R->x1 g=x2 g)->iS d x1 u->iS d x2 u:=
  λ_ _ b1 b2 h1 h2 ho hs j t=>by
   by_cases hg:u*sp d j t∈d.B v d.R
   . let t':Fin 3:=if t=0 then 1 else 0
     have d1:1<=d.d (u*sp d j t) (u*sp d j t'):=by rw[d.l,sD];exact (j9 t).1
     have d3:d.d (u*sp d j t) (u*sp d j t')<=3:=by rw[d.l,sD];exact (j9 t).2
     obtain⟨p1,hp1,_⟩:=bZ d b1 (by rw[<-h1 _ hg,hs j t];exact zO hn)
     have hh:u*sp d j t'∈d.B v d.R:=by have:=cL d p1;rw[<-hp1,d.i] at this;rw[d.k];have:=d.t v (u*sp d j t) (u*sp d j t');have:=j7 d;have:=rg d;omega
     obtain⟨p2,hp2,_⟩:=bZ d b1 (by rw[<-h1 _ hh,hs j t'];exact zO hn)
     rw[h2 _ hg,hp1];rcases qe d (p1:=p1) (p2:=p2) (by rw[<-hp1,<-hp2,d.l];exact d1) (by rw[<-hp1,<-hp2,d.l];exact d3) with ⟨k,r1,_,_,e1,_⟩|⟨c,r1,_,_,e1,_⟩
     . rw[e1,show sp d k r1=co d (.inl (.inl (k,r1))) from rfl,bK];rfl
     . rw[e1,show st d c*_=co d (.inl (.inr (c,r1))) from rfl,bK];rfl
   . rw[<-ho _ hg];exact hs j t
 obtain⟨⟨b0,_,hb0⟩,_⟩:=hv;exact⟨hd _ _ bd b0 (λg hg=>by simp[wb,hg]) hb0 (λg hg=>by simp[wb,hg]),hd _ _ b0 bd hb0 (λg hg=>by simp[wb,hg]) (λg hg=>by simp[wb,hg])⟩
lemma sF {x:F G n}{v:G}(hv:iF d x v) (c:Fin d.C):iN d x (v*st d c) c:=by
 have fB_:=hv;obtain⟨⟨bd,_,hbd⟩,_⟩:=hv
 have bq:∀δ,d.d 1 δ<=d.r/2->x (v*st d c*δ)=bE d bd (st d c*δ):=λδ hδ=>by
  have hm:v*st d c*δ∈d.B v d.R:=by rw[mA];apply d.g;have ht:=d.t 1 (st d c) (st d c*δ);rw[d.m,qg] at ht;have:=d.hR;have:=c.isLt;have:=rg d;have:=j6 d;nlinarith
  rw[hbd _ hm,show v⁻¹*(v*st d c*δ)=st d c*δ by group]
 have rW:rn d x (v*st d c) c:=
  ⟨λt=>by rw[bq _ (q4 d t),show st d c*_=co d (.inl (.inr (c,t))) from rfl,bK];rfl,
   λi=>by rw[bq _ (q5 d i),show st d c*_=co d (.inr (.inl (c,i))) from rfl,bK];rfl,
   λg hg ht hc=>by
    set δ:=(v*st d c)⁻¹*g;have hδ:d.d 1 δ<=d.r/2:=by rw[d.k] at hg;rw[d.i];have:=d.rb;omega
    have hge:g=v*st d c*δ:=iE rfl;rw[hge,bq δ hδ];by_contra hne;obtain⟨p,hp,_⟩:=bZ d bd hne
    rcases p with (⟨j,t⟩|⟨_,t⟩)|(⟨_,i⟩|⟨_,sl⟩)
    . have h:=q6 d j t c hδ;have e:st d c*δ=sp d j t:=hp;rw[e,d.q] at h;omega
    . exact ht t (by rw[hge,(qb d hδ (q4 d t) hp).2])
    . exact hc i (by rw[hge,(qb d hδ (q5 d i) hp).2])
    . have h1:=(d.O sl).1;have e:=(qb d hδ (q3 d sl) hp).2;have:=d.hb;rw[<-e] at h1;rw[d.k] at hg;rw[d.i] at h1;omega⟩
 have eX:∀w∈d.B (v*st d c) (2*d.r),∀c',rn d x w c'->¬((w≠ v*st d c∧ c'=c)∨ d.tr c c'):=λw hw c' hr' bD=>by
  have hm:∀t:Fin 3,w*d.z (ri t)∈d.B v (20*d.R):=λt=>by rw[d.k] at hw ⊢;have:=d.t v (v*st d c) w;have:=d.t v w (w*d.z (ri t));rw[d.m,qg] at*;have:=q4 d t;have:=d.hR;have:=c.isLt;have:=rg d;have:=j6 d;nlinarith
  have hw':w=v*st d c:=by
   rcases rT d fB_ hm (λt=>by rw[hr'.1 t];exact zO hn) with ⟨k,rfl⟩|⟨c2,rfl⟩
   . rw[d.k,d.l] at hw;have:=sL d k 0;have:=d.t 1 (sp d k 0) (st d c);rw[qg,d.c (sp d k 0)] at this;have:=rg d
     have:10*d.r<=10*(c.val+1)*d.r:=by nlinarith
     omega
   . have:c2=c:=by
      by_contra hne;rw[d.k,d.l,dS] at hw
      have h1:1<=(c.val-c2.val:ℤ).natAbs:=by have:c.val≠ c2.val:=λh=>hne (Fin.ext h.symm);omega
      have:=rg d;nlinarith
     rw[this]
  subst hw';have:=nU d hr' rW;subst this;exact bD.elim (λ⟨h,_⟩=>h rfl) (d.tI c')
 refine⟨rW,eX,λi=>by rw[bq _ (q3 d _),show st d c*_=co d (.inr (.inr (c,sM i))) from rfl,bK];rfl,
  λg hg gT nS1=>by
   set δ:=(v*st d c)⁻¹*g;have hδ:d.d 1 δ<=d.r/2:=by rw[d.k] at hg;rwa[d.i]
   have hge:g=v*st d c*δ:=iE rfl;rw[hge,bq δ hδ];by_contra hne;obtain⟨p,hp,_⟩:=bZ d bd hne
   rcases p with (⟨j,t⟩|⟨_,t⟩)|(⟨_,i⟩|⟨_,sl⟩)
   . have h:=q6 d j t c hδ;have e:st d c*δ=sp d j t:=hp;rw[e,d.q] at h;omega
   . rw[hge,d.m,(qb d hδ (q4 d t) hp).2] at gT;have:=d.rl t;have:=d.hb;omega
   . rw[hge,d.m,(qb d hδ (q5 d i) hp).2] at gT;have:=(d.F i).2;omega
   . exact nS1 ⟨sl,by rw[hge,(qb d hδ (q3 d sl) hp).2]⟩⟩
lemma fU {x:F G n}{v u:G}{c:Fin d.C}(hv:iF d x v) (hu:iN d x u c) (hm:u∈d.B v (d.R+d.r)):u=v*st d c:=by
 have h3:∀t:Fin 3,u*d.z (ri t)∈d.B v (20*d.R):=λt=>by rw[d.k] at hm ⊢;have:=d.t v u (u*d.z (ri t));rw[d.m] at this;have:=q4 d t;have:=j7 d;omega
 rcases rT d hv h3 (λt=>by rw[hu.1.1 t];exact zO hn) with ⟨k,rfl⟩|⟨c',rfl⟩
 . exfalso;obtain⟨⟨bd,_,hbd⟩,_⟩:=hv;let g:=v*sp d k 0*d.o (sM 0)
   have gR:g∈d.B v d.R:=by
    rw[d.k];have:=d.t v (v*sp d k 0) g;rw[d.m,d.m] at this
    have:=sL d k 0;have:=q3 d (sM 0);have:=d.hR;have:=d.hC;have:=rg d
    have:2*d.r<=d.R:=by nlinarith
    omega
   obtain⟨p,hp,_⟩:=bZ d bd (by rw[<-hbd g gR,hu.2.2.1 0];exact zO hn)
   have dg:d.d (sp d k 0) (co d p)<=d.r/2:=by
    have h1:d.d (v*sp d k 0) (v*co d p)<=d.r/2:=by rw[show v*co d p=g by rw[<-hp];group,d.m];exact q3 d _
    rwa[d.l] at h1
   rcases p with (⟨j,t⟩|⟨c',t⟩)|(⟨c',i⟩|⟨c',sl⟩)
   . let t':Fin 3:=if t=0 then 1 else 0;let g':=v*sp d j t'
     have t3:1<=d.d g g'∧ d.d g g'<=3:=by rw[show g=v*sp d j t by rw[show co d (.inl (.inl (j,t)))=sp d j t from rfl] at hp;exact iE hp,d.l,sD];exact j9 t
     have hl':x g'=z1 hn:=by rw[hbd g' (d.g (lT (sL d j t') (le_of_lt (j7 d)))),show v⁻¹*g'=co d (.inl (.inl (j,t'))) by rw[co];dsimp[g'];group,bK];rfl
     have iN_:3*d.b < d.d (v*sp d k 0) g'∧ d.d (v*sp d k 0) g'<=d.r/2:=by
      have t1:=d.t (v*sp d k 0) g' g;have t2:=d.t (v*sp d k 0) g g';rw[d.c g' g] at t1;rw[d.m] at t1 t2;have:=(d.O (sM 0)).1;have:=(d.O (sM 0)).2;have:=d.hb;exact⟨by omega,by omega⟩
     by_cases hs:∃sl,g'=v*sp d k 0*d.o sl
     . obtain⟨sl,hs⟩:=hs
       have:=d.P (sM 0) sl λhe=>by dsimp[g] at t3;rw[hs,he,d.q] at t3;omega
       dsimp[g] at t3;rw[hs,d.l] at t3;omega
     . exact zO hn (hl'.symm.trans (hu.2.2.2 g' (by rw[d.k];exact iN_.2) iN_.1 hs))
   . have:=q6 d k 0 c' (q4 d t);dsimp[co] at dg;omega
   . have:=q6 d k 0 c' (q5 d i);dsimp[co] at dg;omega
   . have:=q6 d k 0 c' (q3 d sl);dsimp[co] at dg;omega
 . rw[nU d hu.1 (sF d hv c').1]
lemma lE (bd:B_ d):
 #((d.B 1 d.R).filter λo=>@decide (bE d bd o≠ z0 hn) cp)=
  d.M+(if bd.upper.jx then d.M else 0)+(if bd.lower.jx then d.M else 0)+
  #((univ:Finset (Fin d.C)).filter λc=>@decide (bd.upper.cargo c≠ z0 hn) cp)+
  #((univ:Finset (Fin d.C)).filter λc=>@decide (bd.lower.cargo c≠ z0 hn) cp):=by
 have hb:(d.B 1 d.R).filter (λo=>bE d bd o≠ z0 hn)=(univ.filter λp=>cV d bd p≠ z0 hn).image (co d):=by
  ext o;simp only[mF,mI,mU,true_and,d.k];exact⟨λ⟨_,hl⟩=>let ⟨p,hp,hv⟩:=bZ d bd hl;⟨p,hv,hp.symm⟩,λ⟨p,hv,he⟩=>⟨he ▸ lT (cL d p) (by omega),he ▸ by rwa[bK]⟩⟩
 rw[qk,hb,qy _ (qd d)];have hf2:∀f:Fin 2->ℕ,(∑i:Fin 2,f i)=f 0+f 1:=λf=>by rw[show (univ:Finset (Fin 2))={0,1} by decide,sum_pair (by decide)]
 let bI (a:Fin n):ℕ:=if a=z0 hn then 0 else 1
 let wt (p:C_ d):ℕ:=bI (cV d bd p)
 have bp:∀v:Bool,bI (bC d v true)+bI (bC d v false)=1:=λv=>by cases v<;>simp[bI,bC,zO hn]
 have sp_:#(univ.filter λp:C_ d=>cV d bd p≠ z0 hn)=
   (∑j:Fin (2*d.C+3),∑t:Fin 3,wt (.inl (.inl (j,t))))+(∑c:Fin d.C,∑t:Fin 3,wt (.inl (.inr (c,t))))+
   (∑c:Fin d.C,∑i:Fin d.K,wt (.inr (.inl (c,i))))+(∑c:Fin d.C,∑sl:S_ d,wt (.inr (.inr (c,sl)))):=by
  rw[card_eq_sum_ones,sum_filter,show (∑p,if cV d bd p≠ z0 hn then 1 else 0)=∑p,wt p from sG rfl λp _=>by by_cases h:cV d bd p=z0 hn<;>simp[wt,bI,h]]
  simp only[je,jf];ring
 have sL_:∀c:Fin d.C,(∑sl:S_ d,wt (.inr (.inr (c,sl))))=(d.C+1)+(1+6*d.kb)+
   (if c.val=0 then 8*d.kb+(if bd.upper.jx then d.M else 0)+(if bd.lower.jx then d.M else 0) else 0)+
   bI (bd.upper.cargo c)+bI (bd.lower.cargo c):=λc=>by
  have z1_:bI (z1 hn)=1:=by simp[bI,zO hn]
  have z0_:bI (z0 hn)=0:=by simp[bI]
  simp only[Sl,je,jf,hf2,Fintype.sum_bool,wt,cV,sV,z1_,bp,sK,card_univ,FC,sQ,mul_one];by_cases hc:c.val=0<;>by_cases hu:bd.upper.jx<;>by_cases hl:bd.lower.jx<;>(simp[hc,hu,hl,z1_,z0_,bp];try ring)
 rw[sp_]
 have s1_:(∑j:Fin (2*d.C+3),∑t:Fin 3,wt (.inl (.inl (j,t))))=3*(2*d.C+3):=by simp[wt,cV,bI,zO hn,mul_comm]
 have s2_:(∑c:Fin d.C,∑t:Fin 3,wt (.inl (.inr (c,t))))+(∑c:Fin d.C,∑i:Fin d.K,wt (.inr (.inl (c,i))))=d.rS:=by
  rw[<-sum_add_distrib,d.Sr];refine sG rfl λc _=>?_;simp only[wt,cV,bI,zO hn,↓reduceIte,sK,card_univ,FC,sQ,mul_one]
  congr 1;rw[card_eq_sum_ones,sum_filter];exact sG rfl λi _=>by by_cases h:tB c.val i.val=true<;>simp[h,zO hn]
 have s0_:(∑c:Fin d.C,if c.val=0 then 8*d.kb+(if bd.upper.jx then d.M else 0)+(if bd.lower.jx then d.M else 0) else 0)=8*d.kb+(if bd.upper.jx then d.M else 0)+(if bd.lower.jx then d.M else 0):=by
  rw[sum_eq_single ⟨0,d.hC⟩ (λc _ hc=>if_neg λh=>hc (Fin.ext h)) (λh=>(h (mU _)).elim)];simp
 simp_rw[sL_,sum_add_distrib];simp only[sK,card_univ,FC,sQ,s0_]
 have cf:∀f:Fin d.C->Fin n,(∑c:Fin d.C,bI (f c))=#((univ:Finset (Fin d.C)).filter λc=>@decide (f c≠ z0 hn) cp):=
  λf=>by rw[card_eq_sum_ones,sum_filter];exact sG rfl λc _=>by by_cases h:f c=z0 hn<;>simp[bI,h]
 rw[cf bd.upper.cargo,cf bd.lower.cargo,s1_,add_assoc (3*_),s2_]
 have:=d.Me;have:d.C*d.C+d.C*1=d.C*(d.C+1):=by ring
 have:d.C*1+d.C*(6*d.kb)=d.C*(1+6*d.kb):=by ring
 omega
lemma lQ {x:F G n}{v:G}{bd:B_ d}(he:∀g∈d.B v d.R,x g=bE d bd (v⁻¹*g)):
 #((d.B v d.R).filter λg=>@decide (x g≠ z0 hn) cp)=#((d.B 1 d.R).filter λo=>@decide (bE d bd o≠ z0 hn) cp):=by
 have hb:(d.B v d.R).filter (λg=>x g≠ z0 hn)=((d.B 1 d.R).filter λo=>bE d bd o≠ z0 hn).image (v*·):=by
  ext g;simp only[mF,mI,d.k];exact⟨λ⟨hg,hl⟩=>⟨v⁻¹*g,⟨by rwa[d.i],by rwa[<-he g (by rwa[d.k])]⟩,by group⟩,λ⟨o,⟨ho,hl⟩,hr⟩=>by subst hr;exact⟨by rwa[d.m],by rw[he _ (d.g ho),show v⁻¹*(v*o)=o by group];exact hl⟩⟩
 rw[qk,qk];exact (cA card hb).trans (qy _ (mul_right_injective v))
lemma fD {x:F G n}{v:G}(hv:iF d x v):iS d x v:=by obtain⟨⟨bd,_,hb⟩,_⟩:=hv;exact λj t=>by rw[hb _ (d.g (lT (sL d j t) (le_of_lt (j7 d)))),show v⁻¹*(v*sp d j t)=co d (.inl (.inl (j,t))) by rw[co];group,bK];rfl
lemma pL {m:ℕ}(hm0:0 < m) {x y:F G n}{u:G}(f:Fin m->G) (rad:ℕ) (hi:Injective f) (hr:∀i,d.d 1 (f i)<=rad)
 (hc:#((d.B u rad).filter λg=>@decide (x g≠ y g) cp) < m) (hy:∀i,y (u*f i)=z1 hn):∃q∈d.B u rad,x q≠ z0 hn:=by
 rw[qk] at hc;let fi (g:G):Fin m:=if h:∃i,g=u*f i then h.choose else ⟨0,hm0⟩
 obtain⟨i,_,hni⟩:=exists_mem_notMem_of_card_lt_card (s:=((d.B u rad).filter λg=>x g≠ y g).image fi) (t:=univ) (lt_of_le_of_lt (card_image_le (f:=fi)) (by rw[card_univ,FC];exact hc))
 have hm:=d.g (hr i) (v:=u)
 have he:x (u*f i)=y (u*f i):=by
  by_contra hne;exact hni <| mI.2 ⟨u*f i,by simp[hm,hne],by have hx:∃j,u*f i=u*f j:=⟨i,rfl⟩;simp only[fi,hx,↓reduceDIte];exact (hi (mL hx.choose_spec)).symm⟩
 exact⟨u*f i,hm,by rw[he,hy i];exact zO hn⟩
lemma sP {x y:F G n}{w:G}(hc:#((d.B w d.r).filter λg=>@decide (x g≠ y g) cp)<=d.C) (hs:iS d y w):∃q∈d.B w d.r,x q≠ z0 hn:=
 pL d (by omega) (λj=>sp d j 0) d.r (λ_ _ h=>(qi d h).1) (λj=>sL d j 0) (by omega) (λj=>hs j 0)
lemma tS {x:F G n}{u1 u2:G}{c1 c2:Fin d.C}(h1:iN d x u1 c1) (h2:iN d x u2 c2) (hne:u1≠ u2∨ c1≠ c2):2*d.r < d.d u1 u2:=by
 by_contra hle;push Not at hle;have m1:u2∈d.B u1 (2*d.r):=by rwa[d.k]
 have m2:u1∈d.B u2 (2*d.r):=by rwa[d.k,d.c]
 by_cases he:u1=u2
 . subst he;exact hne.elim (. rfl) (. (nU d h1.1 h2.1))
 . by_cases hc:c1=c2
   . subst hc;exact h1.2.1 u2 m1 c1 h2.1 (Or.inl ⟨Ne.symm he,rfl⟩)
   . exact (d.tT c1 c2 hc).elim (λt=>h1.2.1 u2 m1 c2 h2.1 (Or.inr t)) (λt=>h2.2.1 u1 m2 c1 h1.1 (Or.inr t))
lemma fS {x:F G n}{v w:G}(hv:iF d x v) (hw:iF d x w) (hne:v≠ w):19*d.R < d.d v w:=by by_contra hle;exact hne (sR d (rad:=19*d.R) hv (by rw[d.k];exact le_of_not_gt hle) (by have:=j7 d;omega) le_rfl (by simp) (fD d hw)).symm
lemma wO {x:F G n}{v u:G}{bd:B_ d}(hv:iF d x v) (_hbd:bd.Valid X d.D d.L) (hne:u≠ v):iF d (wb d x v bd) u↔ iF d x u:=
 if hd:d.d v u<=19*d.R then
  ⟨λhfu=>(hne (sR d (rad:=19*d.R) hv (by rw[d.k];exact hd) (by have:=j7 d;omega) le_rfl (by simp) ((wD d hv u).1 (fD d hfu)))).elim,λhfx=>(by have:=fS d hv hfx hne.symm;omega)⟩
 else
  have hag:∀g∈d.B u d.R,wb d x v bd g=x g:=λg hg=>by simp only[wb];rw[if_neg];intro hm;rw[d.k] at hg hm;have:=d.t v g u;rw[d.c g u] at this;omega
  ⟨λ⟨⟨b,hb,he⟩,hg⟩=>⟨⟨b,hb,λg hg'=>(hag g hg').symm.trans (he g hg')⟩,λg hg' h hh' h1 h3 l1 l2=>hg g hg' h hh' h1 h3 ((wP d hv h1 h3).2 ⟨l1,l2⟩).1 ((wP d hv h1 h3).2 ⟨l1,l2⟩).2⟩,
   λ⟨⟨b,hb,he⟩,hg⟩=>⟨⟨b,hb,λg hg'=>(hag g hg').trans (he g hg')⟩,λg hg' h hh' h1 h3 l1 l2=>hg g hg' h hh' h1 h3 ((wP d hv h1 h3).1 ⟨l1,l2⟩).1 ((wP d hv h1 h3).1 ⟨l1,l2⟩).2⟩⟩
lemma wK {x:F G n}{v u:G}{bd:B_ d}(hv:iF d x v) (hu:iF d x u) (hne:u≠ v):dL d (wb d x v bd) u=dL d x u:=by
 have:=fS d hv hu hne.symm;refine dQ d λc sl=>?_;simp only[wb];rw[if_neg]
 intro hm;have hg:=qc d u c sl;rw[d.k] at hg hm;have h1:=d.t v (u*st d c*d.o sl) u;rw[d.c (u*st d c*d.o sl) u] at h1;omega
lemma fB {w u g:G}(gT:21*d.R < d.d w u) (hg:g∈d.B u (20*d.R)):g∉d.B w d.R:=λhm=>by rw[d.k] at hg hm;have:=d.t w g u;rw[d.c g u] at this;omega
lemma nL {x:F G n}{w u:G}(hle:d.d w u<=21*d.R) (he:∀g∈d.B w (22*d.R),g∉d.B w d.R->x g=z0 hn) (gT:19*d.R < d.d w u) (hfu:iF d x u):False:=by
 obtain⟨q,hq,hql⟩:=sP d (x:=x) (y:=x) (by simp) (fD d hfu);rw[d.k] at hq
 exact hql (he q (by rw[d.k];have:=d.t w u q;have:=j7 d;omega) λhm=>by rw[d.k] at hm;have:=d.t w q u;rw[d.c q u] at this;have:=j7 d;omega)
lemma iI {x:F G n}{w p:G}(he:∀g∈d.B w (20*d.R),x g=z0 hn) (hl:d.D/2<=d.d 1 p) (hh:d.d 1 p<=d.D):iF d (iH d x w p) w:=
 ⟨⟨vU G (km d) n hn d.C (some p),qcq X d.D d.L (vu X _ _ p hl hh),λg hg=>by simp[iH,wb,hg]⟩,
  λg hg h hh' h1 h3 l1 l2=>by
   have hm:∀a,a∈d.B w (20*d.R)->iH d x w p a≠ z0 hn->bE d (vU G (km d) n hn d.C (some p)) (w⁻¹*a)≠ z0 hn:=λa ha hl'=>
    if h':a∈d.B w d.R then by simpa[iH,wb,h'] using hl' else (hl' (by simpa[iH,wb,h'] using he a ha)).elim
   obtain⟨p1,hp1,_⟩:=bZ d _ (hm g hg l1);obtain⟨p2,hp2,_⟩:=bZ d _ (hm h hh' l2)
   have:=qe d (p1:=p1) (p2:=p2) (by rw[<-hp1,<-hp2,d.l];exact h1) (by rw[<-hp1,<-hp2,d.l];exact h3);rwa[<-hp1,<-hp2] at this⟩
lemma jg (g:G) (x:F G n):shift g⁻¹ (shift g x)=x:=funext λh=>by dsimp[shift];rw[inv_inv,inv_mul_cancel_left]
lemma jh {P:F G n->G->Prop} (h:∀g x v,P x v->P (shift g x) (g*v)) (g:G) (x:F G n) (v:G):P (shift g x) (g*v)↔ P x v:=
 ⟨λp=>by have:=h g⁻¹ (shift g x) (g*v) p;rwa[jg,inv_mul_cancel_left] at this,h g x v⟩
lemma nH (g:G) (x:F G n) (w:G) (c:Fin d.C):rn d (shift g x) (g*w) c↔ rn d x w c:=
 jh (P:=λy u=>rn d y u c) (λg x w ⟨a,b,e⟩=>⟨λt=>by simpa[shift,mA] using a t,λi=>by simpa[shift,mA] using b i,
  λh hh ht hc=>e (g⁻¹*h) ((d.S g w h _).1 hh) (λt q=>ht t (by rw[show h=g*(g⁻¹*h) by group,q,mA])) (λi q=>hc i (by rw[show h=g*(g⁻¹*h) by group,q,mA]))⟩) g x w
lemma wH (g:G) (x:F G n) (v:G) (bd:B_ d):wb d (shift g x) (g*v) bd=shift g (wb d x v bd):=by
 funext h;dsimp[wb,shift];by_cases hh:g⁻¹*h∈d.B v d.R
 . rw[if_pos ((d.S g v h _).2 hh),if_pos hh,show (g*v)⁻¹*h=v⁻¹*(g⁻¹*h) by group]
 . rw[if_neg (mt (d.S g v h _).1 hh),if_neg hh]
lemma qu {x:F G n}{u:G}(he:∀q∈d.B u d.r,x q=z0 hn) (h:iF d x u):False:=by obtain⟨q,hq,hl⟩:=sP d (x:=x) (y:=x) (by simp) (fD d h);exact hl (he q hq)
end W
noncomputable def qeu {G:Type}[Group G] (ctx:Qa G) (n:ℕ) (hn:2<=n):Qn ctx n hn:=
 let d:=mD ctx n hn
 {
 b:=d.b,C:=d.C,r:=d.r,R:=d.R,D:=d.D,L:=d.L,J:=d.J,M:=d.M,W:=10^6,K:=1000
 hR:=d.hR,hD:=d.hD,hL:=d.hL,hJ:=d.hJ,hW:=rfl,hK:=rfl,hC:=d.hC,hM:=d.hM,hb:=d.hb,qex:=d.rb,qe6:=d.rs
 jE:=iS d,qY:=iN d,qA:=iF d,jp:=λu tr=>u*d.o (sC tr)
 jv:=dT d,qB:=dL d,qT:=wb d,qX:=iH d,jG:=dH d
 qaO:=λ_ _ _ h=>by simp[iS,h _ (d.g (sL d _ _))]
 qby:=λ_ _ u _ h=>qs d (λsl=>h _ (d.g (lT (q3 d sl) (by omega)))) (λg hg _ _=>h g (d.p u (by omega) hg)) (λw hw _ _=>nC d λg hg=>h g (by rw[d.k] at hw hg ⊢;have:=d.t u w g;have:=d.rb;omega))
 qam:=λ_ _ _ _ h=>dC d λsl=>h _ (d.g (lT (q3 d sl) (by omega)))
 jJ:=λ_ _ _=>qt d,jL:=λ_ _ _ h=>dQ d λc sl=>h _ (qc d _ c sl)
 qeg:=λg x v=>by simp[iS,shift];exact forall₂_congr λj t=>by rw[show g⁻¹*(g*v*sp d j t)=v*sp d j t by group]
 qco:=λg x u c=>jh (P:=λy w=>iN d y w c) (λg x u ⟨a1,a2,a3,a4⟩=>⟨(nH d g x u c).2 a1,
  λw hw c' h hb=>a2 (g⁻¹*w) ((d.S g u w _).1 hw) c' ((nH d g x (g⁻¹*w) c').1 (by simpa using h)) (hb.imp (λ⟨q,hc⟩=>⟨λe=>q (by rw[<-e];group),hc⟩) id),
  λi=>by simpa[shift,mA] using a3 i,λh hh hg hn'=>a4 (g⁻¹*h) ((d.S g u h _).1 hh) (by rw[<-d.l g];simpa using hg) λ⟨sl,e⟩=>hn' ⟨sl,by rw[show h=g*(g⁻¹*h) by group,e,mA]⟩⟩) g x u
 vA:=λg x v=>jh (P:=iF d) (λg x v ⟨⟨b,hb,he⟩,hg⟩=>⟨⟨b,hb,λh hh=>by simpa[shift,show v⁻¹*(g⁻¹*h)=(g*v)⁻¹*h by group] using he (g⁻¹*h) ((d.S g v h _).1 hh)⟩,
  λh1 m1 h2 m2 d1 d3 l1 l2=>by simpa[show v⁻¹*(g⁻¹*h1)=(g*v)⁻¹*h1 by group,show v⁻¹*(g⁻¹*h2)=(g*v)⁻¹*h2 by group] using hg (g⁻¹*h1) ((d.S g v h1 _).1 m1) (g⁻¹*h2) ((d.S g v h2 _).1 m2) (by rw[<-d.l g];simpa using d1) (by rw[<-d.l g];simpa using d3) l1 l2⟩) g x v
 qbz:=λ_ _ _=>by simp[mA],qbC:=λ_ _ _ _=>dC d λ_=>by simp[shift,mA]
 vB:=λ_ _ _=>dQ d λ_ _=>by simp[shift,mA],qbi:=λ_ _ _ _=>wH d _ _ _ _
 qbf:=λ_ _ _ _=>wH d _ _ _ _,qbh:=λg _ w=>funext λh=>by dsimp[dH,shift];by_cases hh:g⁻¹*h∈d.B w d.R<;>simp[d.S,hh]
 qch:=λ_ hs=>zO hn (hs ⟨0,by omega⟩ 0).symm,qbJ:=λ_ _ hs=>zO hn (hs.1.1 0).symm
 jS:=λ_ _=>fD d,qaS:=λ_ _ c hv=>sF d hv c,qag:=λ_ _ _ _ hv hu hm=>fU d hv hu hm
 vN:=λx v c hv=>by obtain⟨⟨bd,hbd,he⟩,_⟩:=hv;change dT d x (v*st d c) c=_;rw[dC d (y:=λg=>bE d bd (v⁻¹*g)) λsl=>he _ (qc d v c sl),dE d bd hbd v c,dK d he hbd]
 jn:=λx v hv=>by obtain⟨⟨bd,hbd,he⟩,_⟩:=hv;rwa[dK d he hbd]
 qb1:=λ_ _ _=>fS d,qeh:=λ_ _ _ _ _=>tS d
 vo:=λ_ tr=>by rw[ctx.vj];exact q3 d (sC tr),qdj:=λ_ tr=>by rw[ctx.vj];change 3*d.b < d.d 1 _;have:=(d.O (sC tr)).1;have:=d.hb;omega
 qcO:=λ_=>by rw[ctx.vm];exact d.P (sC .upper) (sC .lower) (by simp[sC,t2]),qcV:=λ_ _ _ _=>⟨rfl,rfl⟩
 vD:=λx v hv=>by obtain⟨⟨bd,hbd,he⟩,_⟩:=hv;rw[dK d he hbd,lQ d he];simpa using lE d bd
 qbs:=λx u c tr a hu=>by
  set k:=u*d.o (sC tr);set y:=update x k a
  have nS1:∀sl,sl≠ sC tr->u*d.o sl≠ k:=λsl h he=>h (d.oi (mL he))
  have hr:∀w c',rn d y w c'↔ rn d x w c':=λw c'=>
   if hk:k∈d.B w d.b then
    have hno:∀z,(z=x∨ z=y)->¬rn d z w c':=λz hz rW=>by
     have hl:∀t:Fin 3,∃sl,w*d.z (ri t)=u*d.o sl:=λt=>by
      by_contra hn';have:=d.t u k (w*d.z (ri t));have:=d.t k w (w*d.z (ri t));have:=d.t u (w*d.z (ri t)) k;have:=d.t (w*d.z (ri t)) w k;rw[d.k] at hk;rw[d.c k w] at*;rw[d.m] at*;rw[d.c (w*d.z (ri t)) w,d.m] at*;have:=d.O (sC tr);have:=d.hb;have:=d.rl t
      have hx0:=hu.2.2.2 _ (by rw[d.k];omega) (by omega) hn'
      exact zO hn ((rW.1 t).symm.trans (hz.elim (λe=>by rw[e,hx0]) λe=>by rw[e];dsimp[y];rw[uG x a (λh=>hn' ⟨sC tr,h⟩),hx0]))
     obtain⟨s0,e0⟩:=hl 0;obtain⟨s1,e1⟩:=hl 1
     have:=d.P s0 s1 λhe=>absurd (cA Fin.val (d.rj (mL (e0.trans (he ▸ e1.symm))))) (by simp)
     have h01:d.d (u*d.o s0) (u*d.o s1)=1:=by rw[<-e0,<-e1,d.l,d.w];simp[ri]
     rw[d.l] at h01;omega
    ⟨λh=>(hno y (Or.inr rfl) h).elim,λh=>(hno x (Or.inl rfl) h).elim⟩
   else nC d λg hg=>uG x a λhe=>hk (by rwa[<-he])
  refine⟨λw c'=>
   if wU:w=u then by
    subst w;have hno:∀{sl},sl≠ sC tr->y (u*d.o sl)=x (u*d.o sl):=λh=>uG x a (nS1 _ h)
    exact⟨λ⟨a1,a2,a3,a4⟩=>⟨(hr u c').1 a1,λw' hw' c'' h r=>a2 w' hw' c'' ((hr w' c'').2 h) r,λi=>(hno (by simp[sM,sC])).symm.trans (a3 i),
       λg hg ht hn'=>(uG x a (λhe=>hn' ⟨sC tr,he⟩)).symm.trans (a4 g hg ht hn')⟩,
     λ⟨a1,a2,a3,a4⟩=>⟨(hr u c').2 a1,λw' hw' c'' h r=>a2 w' hw' c'' ((hr w' c'').1 h) r,λi=>(hno (by simp[sM,sC])).trans (a3 i),
       λg hg ht hn'=>(uG x a (λhe=>hn' ⟨sC tr,he⟩)).trans (a4 g hg ht hn')⟩⟩
   else
    have hf:∀g,2*d.r < d.d w u->g∈d.B w (d.r/2)->y g=x g:=λg gT hg=>uG x a λhe=>by rw[he,d.k] at hg;have:=d.t w k u;rw[d.c k u,d.m] at this;have:=q3 d (sC tr);omega
    ⟨λhy=>
      let gT:2*d.r < d.d w u:=by
       by_contra hle
       have m1:w∈d.B u (2*d.r):=by rw[d.k,d.c];omega
       have m2:u∈d.B w (2*d.r):=by rw[d.k];omega
       by_cases hc:c'=c
       . exact hu.2.1 w m1 c' ((hr w c').1 hy.1) (Or.inl ⟨wU,hc⟩)
       . exact (d.tT c c' (Ne.symm hc)).elim (λt=>hu.2.1 w m1 c' ((hr w c').1 hy.1) (Or.inr t)) (λt=>hy.2.1 u m2 c ((hr u c).2 hu.1) (Or.inr t))
      (qs d (λsl=>hf _ gT (d.g (q3 d sl))) (λg hg _ _=>hf g gT hg) (λw' _ c'' _=>hr w' c'')).1 hy,
     λhx=>(qs d (λsl=>(hf _ (tS d hx hu (Or.inl wU)) (d.g (q3 d sl))).symm) (λg hg _ _=>(hf g (tS d hx hu (Or.inl wU)) hg).symm) (λw' _ c'' _=>(hr w' c'').symm)).1 hx⟩,
   λw c' hw hne=>dC d λsl=>uG x a λhe=>by have:=tS d hw hu hne;have:=d.t w k u;rw[d.c k u] at*;have:=q3 d (sC tr);have:=q3 d sl;have:d.d u k=d.d 1 (d.o (sC tr)):=d.m u (d.o (sC tr));have:=d.m w (d.o sl);rw[he] at this;have:=j6 d;omega,
   by have hm:=λt f=>rV d (x:=y) (y:=x) (u:=u) (v:=u) (mk:=λj b=>sE t f j b) λ_=>uG x a (nS1 _ (by simp[sE,sC]))
      have hb:=λt f=>rC d (x:=y) (y:=x) (u:=u) (v:=u) (mk:=λj b=>sE t f j b) λ_=>uG x a (nS1 _ (by simp[sE,sC]))
      cases tr<;>(unfold dT QB.vP;congr 1<;>first
       | exact ql (by rw[show y=update x k a from rfl,uG x a (nS1 (sH true) (by intro h;cases h))])
       | exact update_self k a x
       | exact uG x a (nS1 _ (by intro h;cases h))
       | (congr 1<;>[exact hm _ _;exact hm _ _;exact cA (qp d) (hb _ _)]))⟩
 qa2:=λx v c tr a hv=>by
  have fV:=hv;obtain⟨⟨bd,hbd,he⟩,_⟩:=hv;have dC_:=dK d he hbd
  set b':=bd.vP tr c a;have bV:b'.Valid ctx d.D d.L:=by cases tr<;>exact hbd
  set k:=v*st d c*d.o (sC tr)
  have uP:update x k a=wb d x v b':=by
   funext g;have hm:k∈d.B v d.R:=qc d v c (sC tr);by_cases hg:g=k
   . subst g;rw[update_self];simp only[wb,hm,↓reduceIte,k,qf,bK,b'];cases tr<;>simp[cV,sV,Qd.vP,Qp.vP]
   . rw[uG x a hg];by_cases mB_:g∈d.B v d.R
     . rw[show wb d x v b' g=bE d b' (v⁻¹*g) by simp[wb,mB_],he g mB_];by_cases hx:∃p,v⁻¹*g=co d p
       . obtain⟨p,hp⟩:=hx;rw[hp,bK,bK];rcases p with (_|_)|(_|⟨c',sl'⟩)<;>first|rfl|(
          have cN:c'=c->sl'=sC tr->False:=λhc hs=>hg (by rw[hc,hs] at hp;simpa[k,co,mA] using iE hp)
          rcases sl' with ((_|t')|(_|⟨_,_,_,_⟩))|(⟨_,_,_⟩|(⟨t',_,_,_⟩|⟨_,_⟩))<;>cases tr<;>first|rfl|(match t' with|⟨0,_⟩|⟨1,_⟩=>simp[cV,sV,b',Qd.vP,Qp.vP,mB,bt];try rw[update_of_ne (λhc=>cN hc rfl)]))
       . simp[bE,hx]
     . simp[wb,mB_]
  change (∀w,iF d (update x k a) w↔ iF d x w)∧(∀w,iS d (update x k a) w↔ iS d x w)∧(∀w,iF d x w->w≠ v->dL d (update x k a) w=dL d x w)∧ dL d (update x k a) v=(dL d x v).vP tr c a;rw[uP];exact⟨λw=>if hw:w=v then by subst w;exact⟨λ_=>fV,λ_=>wF d fV bV⟩ else wO d fV bV hw,wD d fV,λw hw hne=>wK d fV hw hne,by rw[dK d (λg hg=>by simp[wb,hg]) bV,dC_]⟩
 jt:=λ_ _ _ _ hg=>by simp[wb,hg],jC:=λ_ _ _=>wF d
 jD:=λ_ _ _ _ hbd=>dK d (λg hg=>by simp[wb,hg]) hbd
 vk:=λ_ _ _ _=>wO d,va:=λ_ _ _ _ hv _ hu=>wK d hv hu
 vh:=λ_ _ _ u hv _=>wD d hv u
 qaz:=λx v bd u c hv hbd=>by
  have hw:=wF d hv hbd
  have hag:∀z,iF d z v->u≠ v*st d c->iN d z u c->∀g∈d.B u d.r,wb d x v bd g=x g:=λz hz hne hu g hg=>by
   by_contra hd;obtain⟨c',sl,rfl⟩:=wS d hv hd
   have:=tS d hu (sF d hz c') (if hc:c=c' then Or.inl (hc ▸ hne) else Or.inr hc)
   rw[d.k] at hg;have hg':d.d u (v*st d c'*d.o sl)<=d.r:=by simpa[co,mA] using hg
   have ht:=d.t u (v*st d c'*d.o sl) (v*st d c');rw[d.c (v*st d c'*d.o sl) (v*st d c'),d.m] at ht;have:=q3 d sl;have:=j6 d;have:=rg d;omega
  have h0:∀sl:S_ d,u*d.o sl∈d.B u d.r:=λsl=>d.g (lT (q3 d sl) (by omega))
  exact⟨if he:u=v*st d c then by rw[he];exact⟨λ_=>sF d hv c,λ_=>sF d hw c⟩
    else ⟨λhy=>(qs d (λsl=>hag _ hw he hy _ (h0 sl)) (λg hg _ _=>hag _ hw he hy g (d.p u (by omega) hg)) (λw _ c' _=>wR d hv hbd w c')).1 hy,
     λhx=>(qs d (λsl=>(hag x hv he hx _ (h0 sl)).symm) (λg hg _ _=>(hag x hv he hx g (d.p u (by omega) hg)).symm) (λw _ c' _=>(wR d hv hbd w c').symm)).1 hx⟩,
   λhu hne=>dC d λsl=>hag x hv hne hu _ (h0 sl)⟩
 vS:=λx y v hx hy hd g hg=>by obtain⟨⟨bx,hbx,hxe⟩,_⟩:=hx;obtain⟨⟨by_,hby,hye⟩,_⟩:=hy;rw[dK d hxe hbx,dK d hye hby] at hd;rw[hxe g hg,hye g hg,hd]
 jP:=λ_ _ _ _ hg=>by simp[iH,wb,hg]
 jQ:=λx w p he hl hh=>⟨iI d he hl hh,dK d (λg hg=>by simp[iH,wb,hg]) (qcq ctx d.D d.L (vu ctx _ _ p hl hh))⟩
 qaH:=λx w p u he hl hh hs=>
  if hd:d.d w u<=19*d.R then Or.inl (sR d (rad:=19*d.R) (iI d he hl hh) (by rw[d.k];exact hd) (by have:=j7 d;omega) le_rfl (by simp) hs)
  else Or.inr λj t=>by
   have hn':u*sp d j t∉d.B w d.R:=λhm=>by rw[d.k] at hm;have:=d.t w (u*sp d j t) u;rw[d.c (u*sp d j t),d.m] at this;have:=sL d j t;have:=j7 d;omega
   simpa[iH,wb,hn'] using hs j t
 vM:=λx w p u he hl hh hne=>
  if hd:d.d w u<=21*d.R then
   ⟨λhfu=>(nL d hd (λg hg hn'=>by simpa[iH,wb,hn'] using he g hg) (fS d (iI d (λg hg=>he g (d.p w (by omega) hg)) hl hh) hfu hne.symm) hfu).elim,
    λhfu=>(qu d (λq hq=>he q (by rw[d.k] at hq ⊢;have:=d.t w u q;have:=j7 d;omega)) hfu).elim⟩
  else have gT:21*d.R < d.d w u:=by omega
   qt d λg hg=>by simp[iH,wb,fB d gT hg]
 vJ:=λx w p u he _ _ hfu _=>by
  have gT:21*d.R < d.d w u:=by by_contra hle;exact qu d (λq hq=>he q (by rw[d.k] at hq ⊢;have:=d.t w u q;have:=j7 d;omega)) hfu
  exact dQ d λc sl=>by simp[iH,wb,fB d gT (d.p u (by omega) (qc d u c sl))]
 qbV:=λx w p he _ _ hfin=>by
  set y:=iH d x w p;let bd:=vU G (km d) n hn d.C (some p);let B:Set G:={g|g∈d.B w d.R∧ y g≠ z0 hn}
  have sp_:jw hn y=jw hn x∪B:=by
   ext g;simp[jw,B,Set.mem_union,Set.mem_ofPred_eq];by_cases hg:g∈d.B w d.R
   . simp[hg,he g hg]
   . simp[hg,show y g=x g by simp[y,iH,wb,hg]]
  have fI:B.Finite:=(d.B w d.R).finite_toSet.subset λ_ h=>h.1
  have cI1:B.ncard=d.M:=by rw[show B=(((d.B w d.R).filter λg=>@decide (y g≠ z0 hn) cp):Set G) by ext;simp[B],Set.ncard_coe_finset,lQ d (bd:=bd) (λg hg=>by simp[y,iH,wb,hg,bd])];simpa[bd,vU,jB] using lE d bd
  refine⟨by rw[Qb,sp_];exact hfin.union fI,?_⟩
  have hd:Disjoint (jw hn x) B:=Set.disjoint_left.2 λg hx iN_=>absurd (he g iN_.1) hx
  rw[qL,qL];exact (cA Set.ncard sp_).trans ((Set.ncard_union_eq hd hfin fI).trans (by rw[cI1]))
 jU:=λ_ _ _ hg=>by simp[dH,hg],jX:=λ_ _ _ hg=>by simp[dH,hg]
 qbd:=λ_ w _ he=>funext λg=>by by_cases hg:g∈d.B w d.R<;>simp[dH,iH,wb,hg,he]
 qbc:=λx w p hfw dC_=>funext λg=>by
  by_cases hg:g∈d.B w d.R
  . obtain⟨⟨bd,hbd,he⟩,_⟩:=hfw;have:=dK d he hbd;rw[dC_] at this;simp[iH,wb,hg,he g hg,this]
  . simp[iH,wb,dH,hg]
 qaj:=λx w u hfw he hne=>
  if hd:d.d w u<=21*d.R then
   ⟨λhfu=>(qu d (λq hq=>by
    dsimp[dH];split_ifs with hm
    . rfl
    . exact he q (by rw[d.k] at hq ⊢;have:=d.t w u q;have:=j7 d;omega) hm) hfu).elim,
    λhfu=>(nL d hd he (fS d hfw hfu hne.symm) hfu).elim⟩
  else have gT:21*d.R < d.d w u:=by omega
   qt d λg hg=>by simp[dH,fB d gT hg]
 qab:=λx w u hfw he hfu hne=>by
  have gT:21*d.R < d.d w u:=by by_contra hle;exact nL d (by omega) he (fS d hfw hfu hne.symm) hfu
  exact dQ d λc sl=>by simp[dH,fB d gT (d.p u (by omega) (qc d u c sl))]
 qaU:=λ_ _ _ hs j t=>by
  have h:=hs j t;dsimp[dH] at h;split_ifs at h
  . exact absurd h.symm (zO hn)
  . exact h
 qaZ:=λx k a=>by
  set y:=update x k a
  let rc (z:F G n):=((d.B k d.b).filter λw=>∃c,rn d z w c).image λw=>if h:∃c,rn d z w c then h.choose else ⟨0,d.hC⟩
  have rC_:∀z,#(rc z)<=1+d.N d.b/(d.b/4):=λz=>card_image_le.trans (by simpa only[qk] using cR d z k)
  obtain⟨I,hI3,hdj,hdm⟩:=d.tG (rc x∪rc y) (by rw[d.se];have:=(card_union_le (rc x) (rc y)).trans (aL (rC_ x) (rC_ y));dsimp[CD.N] at*;omega)
  have rS_:∀c∈I,∀w c',(c'=c∨ d.tr c c')->(rn d y w c'↔ rn d x w c'):=λc hc w c' hr=>
   if hw:w∈d.B k d.b then
    have hn':c'∉rc x∪rc y:=λhm=>hr.elim (λhe=>dJ.1 hdj hc (he ▸ hm)) (λht=>d.tA c' c (hdm c hc c' hm) ht)
    have hno:∀z,c'∉rc z->¬rn d z w c':=λz hz rW=>hz <| mI.2 ⟨w,mF.2 ⟨hw,c',rW⟩,by have hx:∃c'',rn d z w c'':=⟨c',rW⟩;simp only[hx,↓reduceDIte];exact nU d hx.choose_spec rW⟩
    ⟨λh=>(hno y (λhm=>hn' (mem_union_right _ hm)) h).elim,λh=>(hno x (λhm=>hn' (j0 _ hm)) h).elim⟩
   else nC d λg hg=>uG x a λhe=>by rw[he,d.k,d.c] at hg;exact hw (by rwa[d.k])
  let hit (z:F G n):=I.filter λc=>∃u,iN d z u c∧ k∈d.B u d.r
  have hhl:∀z,#(hit z)<=1:=λz=>card_le_one.2 λc1 h1 c2 h2=>by
   by_contra hne;obtain⟨u1,s1,k1⟩:=(mF.1 h1).2;obtain⟨u2,s2,k2⟩:=(mF.1 h2).2
   have:=tS d s1 s2 (Or.inr hne);rw[d.k] at k1 k2;have:=d.t u1 k u2;rw[d.c k u2] at this;omega
  obtain⟨c,cM_⟩:=card_pos.1 (show 0 < #(I \ (hit x∪hit y)) by have:=qv (union_subset (filter_subset _ _) (filter_subset _ _):hit x∪hit y⊆I);have:=(card_union_le (hit x) (hit y)).trans (aL (hhl x) (hhl y));omega)
  have cI_:=(mS.1 cM_).1
  have hnz:∀z,(z=x∨ z=y)->∀u,iN d z u c->k∉d.B u d.r:=λz hz u hs hk=>(mS.1 cM_).2 (hz.elim (λe=>j0 _ (mF.2 ⟨cI_,u,e ▸ hs,hk⟩)) (λe=>mem_union_right _ (mF.2 ⟨cI_,u,e ▸ hs,hk⟩)))
  exact⟨c,λu=>if hk:k∈d.B u d.r then ⟨λh=>(hnz y (Or.inr rfl) u h hk).elim,λh=>(hnz x (Or.inl rfl) u h hk).elim⟩ else
   have hag:∀g∈d.B u (d.r/2),y g=x g:=λg hg=>uG x a λhe=>hk (he ▸ d.p u (by omega) hg)
   qs d (λsl=>hag _ (d.g (q3 d sl))) (λg hg _ _=>hag g hg) (λw _ c' hr=>rS_ c cI_ w c' hr),hnz x (Or.inl rfl)⟩
 vZ:=λ_ _ _ _ hv he hw hs=>sR d (rad:=5*d.R) hv hw (by have:=j7 d;omega) (by omega) he hs
 qbe:=λ_ _ _ hv hw hs=>sR d hv hw (by have:=j7 d;omega) le_rfl (by simp) hs
 v3:=λ_ _ _ _ hc hs=>pL d (by omega) (λi=>d.o (sM i)) (d.r/2) (λ_ _ h=>by simpa[sM] using d.oi h) (λ_=>q3 d _) (Nat.lt_succ_of_le hc) hs.2.2.1
 jO:=λ_ _ _=>sP d}
end OMA.MO364509.Qah
namespace OMA.MO364509.Qag
open Function Finset OMA.S_mo_364509 OMA.MO364509.V9
section LiveHelpers
variable {G : Type} {n : ℕ}
noncomputable def vR (hn : 2 ≤ n) (s : Finset G) (x : G → Fin n) : ℕ :=
  (s.filter (fun g => @decide (x g ≠ ⟨0,by omega⟩) (Classical.propDecidable _))).card
lemma qdH {hn : 2 ≤ n} (s : Finset G) (x : G → Fin n) :
    vR hn s x = Set.ncard (jw hn x ∩ (s : Set G)):=by
  classical
  have h : ((s.filter (fun g => @decide (x g ≠ ⟨0,by omega⟩)
      (Classical.propDecidable _)) : Finset G) : Set G) = jw hn x ∩ (s : Set G):=by
    ext g;simp [jw,and_comm]
  rw [vR,← Set.ncard_coe_finset,h]
lemma qcn {hn : 2 ≤ n} (s : Finset G) {x : G → Fin n} (hx : Qb hn x) :
    qL hn x = Set.ncard (jw hn x \ (s : Set G)) + vR hn s x:=by
  have hu : jw hn x = (jw hn x \ (s : Set G)) ∪ (jw hn x ∩ (s : Set G)):=by
    ext g;by_cases hg : g ∈ (s : Set G) <;> simp
  have hd : Disjoint (jw hn x \ (s : Set G)) (jw hn x ∩ (s : Set G)) :=
    Set.disjoint_sdiff_left.mono_right Set.inter_subset_right
  calc
    qL hn x = Set.ncard ((jw hn x \ (s : Set G)) ∪ (jw hn x ∩ (s : Set G))):=by
      rw [qL,← hu]
    _ = Set.ncard (jw hn x \ (s : Set G)) + Set.ncard (jw hn x ∩ (s : Set G)) :=
      Set.ncard_union_eq hd (hx.subset Set.sdiff_subset) (hx.subset Set.inter_subset_left)
    _ = Set.ncard (jw hn x \ (s : Set G)) + vR hn s x:=by rw [← qdH]
lemma v1 {hn : 2 ≤ n} {s : Finset G} {x y : G → Fin n}
    (hx : Qb hn x) (hout : ∀ g,g ∉ s → y g = x g) : Qb hn y :=
  (hx.union s.finite_toSet).subset fun g hg => by
    by_cases hs : g ∈ s
    · exact Or.inr hs
    · exact Or.inl (by show x g ≠ ⟨0,by omega⟩;rw [← hout g hs];exact hg)
lemma qea {hn : 2 ≤ n} {s : Finset G} {x y : G → Fin n}
    (hx : Qb hn x) (hout : ∀ g,g ∉ s → y g = x g)
    (hcard : vR hn s y = vR hn s x) : qL hn y = qL hn x:=by
  rw [qcn s (v1 hx hout),qcn s hx,hcard]
  congr 2;ext g;simp only [Set.mem_sdiff,mem_coe,jw,Set.mem_ofPred_eq]
  exact ⟨fun ⟨hg,hs⟩ => ⟨by rwa [← hout g hs],hs⟩,fun ⟨hg,hs⟩ => ⟨by rwa [hout g hs],hs⟩⟩
lemma qa6 {hn : 2 ≤ n} {α : Type*} [DecidableEq G] [DecidableEq α] (S : Finset α)
    (f : α → Finset G) (hdisj : (S : Set α).PairwiseDisjoint f) (x : G → Fin n) :
    vR hn (S.biUnion f) x = ∑ a ∈ S,vR hn (f a) x:=by
  classical
  simp only [vR,filter_biUnion]
  exact card_biUnion fun a ha b hb hne =>
    (hdisj ha hb hne).mono (filter_subset _ _) (filter_subset _ _)
lemma qdI {hn : 2 ≤ n} {s : Finset G} {x y : G → Fin n} (hxy : ∀ g ∈ s,x g = y g) :
    vR hn s x = vR hn s y:=by
  classical
  unfold vR
  exact congrArg Finset.card (Finset.filter_congr fun g hg => by rw [hxy g hg])
lemma qa0 {hn : 2 ≤ n} {T : Set G} {f : G → Finset G} {x : G → Fin n}
    (hx : Qb hn x)
    (hdisj : ∀ u ∈ T,∀ v ∈ T,u ≠ v → Disjoint (f u) (f v))
    (hlive : ∀ u ∈ T,∃ q ∈ f u,x q ≠ ⟨0,by omega⟩) : T.Finite:=by
  let pick : T → jw hn x:=fun u => ⟨(hlive u.1 u.2).choose,(hlive u.1 u.2).choose_spec.2⟩
  have hinj : Function.Injective pick:=fun u v huv => by
    by_contra hne
    have hval : (hlive u.1 u.2).choose = (hlive v.1 v.2).choose:=congrArg Subtype.val huv
    exact Finset.disjoint_left.1 (hdisj u.1 u.2 v.1 v.2 (Subtype.coe_ne_coe.2 hne))
      (hlive u.1 u.2).choose_spec.1 (hval ▸ (hlive v.1 v.2).choose_spec.1)
  have : Finite (jw hn x):=hx.to_subtype
  have : Finite T:=Finite.of_injective pick hinj
  exact Set.toFinite T
end LiveHelpers
section Helpers
variable {G : Type} [Group G] {ctx : Qa G} {n : ℕ} {hn : 2 ≤ n}
variable (sp : Qn ctx n hn)
lemma qeB : 0 < sp.r:=by have:=sp.qex;omega
lemma qeC : 0 < sp.R:=lt_trans (qeB sp) (vv sp)
lemma VS : 100 * sp.R < sp.D / 2:=by
  have:=sp.hD;have:=qeC sp;omega
private lemma qdv {u v g : G} {r₁ r₂ r : ℕ}
    (h1 : ctx.qH u v ≤ r₁) (hg : g ∈ ctx.qD v r₂) (h : r₁ + r₂ ≤ r) :
    g ∈ ctx.qD u r:=by
  rw [ctx.qO] at hg ⊢;have:=ctx.qJ u v g;omega
private lemma qeY {u v g : G} {r₁ r₂ r : ℕ}
    (h1 : ctx.qH v u ≤ r₁) (hg : g ∈ ctx.qD v r₂) (h : r₁ + r₂ ≤ r) :
    g ∈ ctx.qD u r:=qdv (by rwa [ctx.qK]) hg h
private lemma qe1 {u v w : G} {r₁ r₂ r : ℕ}
    (h1 : ctx.qH u v ≤ r₁) (h2 : ctx.qH v w ≤ r₂) (h : r₁ + r₂ ≤ r) :
    ctx.qH u w ≤ r:=by have:=ctx.qJ u v w;omega
lemma qcJ {v w u : G} (hd : sp.D / 2 ≤ ctx.qH v w)
    (hu : u ∈ ctx.qD w (20 * sp.R)) : u ∉ ctx.qD v sp.R:=fun hv => by
  have:=VS sp;rw [ctx.qO] at hu hv
  rw [ctx.qK] at hu;have:=qe1 hv hu le_rfl;omega
lemma qbb {v w u : G} (hd : sp.D / 2 ≤ ctx.qH v w)
    (hu : u ∈ ctx.qD v (20 * sp.R)) : u ∉ ctx.qD w sp.R :=
  qcJ sp (by rwa [ctx.qK]) hu
private lemma qeq {x y : G → Fin n} {v : G}
    (hx : sp.qA x v) (hy : sp.qA y v)
    (hd : sp.qB x v = sp.qB y v) :
    ∀ g ∈ ctx.qD v sp.R,x g = y g:=sp.vS x y v hx hy hd
lemma qbK {x y : G → Fin n} {v : G}
    {bd : Qd G (ctx.b (2 * sp.J) + 1) n hn sp.C}
    (hx : sp.qA x v) (hy : sp.qA y v)
    (hbd : bd.Valid ctx sp.D sp.L) :
    ∀ g ∈ ctx.qD v sp.R,sp.qT x v bd g = sp.qT y v bd g :=
  sp.vS _ _ v
    (sp.jC x v bd hx hbd) (sp.jC y v bd hy hbd)
    (by rw [sp.jD x v bd hx hbd,sp.jD y v bd hy hbd])
lemma qep {x y : G → Fin n} {w pred : G}
    (hx : ∀ g ∈ ctx.qD w (20 * sp.R),x g = ⟨0,by omega⟩)
    (hy : ∀ g ∈ ctx.qD w (20 * sp.R),y g = ⟨0,by omega⟩)
    (hlo : sp.D / 2 ≤ ctx.qH 1 pred) (hhi : ctx.qH 1 pred ≤ sp.D) :
    ∀ g ∈ ctx.qD w sp.R,
      sp.qX x w pred g = sp.qX y w pred g:=by
  have ⟨hfx,hdx⟩:=sp.jQ x w pred hx hlo hhi
  have ⟨hfy,hdy⟩:=sp.jQ y w pred hy hlo hhi
  exact sp.vS _ _ w hfx hfy (hdx.trans hdy.symm)
lemma qeE {x : G → Fin n} {v : G} (hv : sp.qA x v) :
    ∃ q ∈ ctx.qD v sp.R,x q ≠ ⟨0,by omega⟩:=by
  obtain ⟨q,hq,hl⟩:=sp.jO x x v (by simp) (sp.jS x v hv)
  exact ⟨q,ctx.jl v (le_of_lt (vv sp)) hq,hl⟩
lemma qdM {x : G → Fin n} {v w : G}
    (hv : sp.qA x v) (hw : sp.qA x w) (hne : v ≠ w) :
    Disjoint (ctx.qD v sp.R) (ctx.qD w sp.R):=by
  rw [Finset.disjoint_left];intro g hgv hgw;rw [ctx.qO] at hgv hgw
  have:=sp.qb1 x v w hv hw hne
  have:=ctx.qJ v g w;rw [ctx.qK g w] at this;omega
noncomputable def rWt {keyMod : ℕ} (M : ℕ) (rec : Qp G keyMod n hn sp.C) : ℕ :=
  (if rec.jx then M else 0) +
  ((univ : Finset (Fin sp.C)).filter (fun c =>
    @decide (rec.cargo c ≠ ⟨0,by omega⟩) (Classical.propDecidable _))).card
lemma qd9 {x : G → Fin n} {v : G} (hv : sp.qA x v) :
    vR hn (ctx.qD v sp.R) x =
      sp.M + rWt sp sp.M (sp.qB x v).upper +
        rWt sp sp.M (sp.qB x v).lower:=by
  have:=sp.vD x v hv;unfold vR rWt;omega
lemma qem (M : ℕ) [NeZero (ctx.b (2 * sp.J) + 1)] :
    rWt sp M (jB G (ctx.b (2 * sp.J) + 1) n hn sp.C) = 0:=by
  simp [rWt,jB]
lemma qb7 (Qf : Fin sp.C → (G → Fin n) → (G → Fin n))
    {rE : ℕ} (hE : ∀ c,Qh ctx (Qf c) rE) (cs : List (Fin sp.C)) :
    Qh ctx (qW sp Qf cs) (cs.length * rE):=by
  induction cs using List.reverseRecOn with
  | nil => intro _ _ g h;exact h g (ctx.vr g _)
  | append_singleton cs c ih =>
    have hc : qW sp Qf (cs ++ [c]) = Qf c ∘ qW sp Qf cs :=
      funext fun x => by simp [qW]
    rw [hc,List.length_append,List.length_singleton,
      show (cs.length + 1) * rE = rE + cs.length * rE by ring]
    exact vb (hE c) ih
private lemma qdy {R₁ R₂ : ℕ} {u₁ t₁ u₂ t₂ : G}
    (d₁ : ctx.qH u₁ t₁ ≤ R₁) (d₂ : ctx.qH u₂ t₂ ≤ R₁)
    (hc : ctx.qH u₁ u₂ ≤ R₂ ∨ ctx.qH u₁ t₂ ≤ R₂ ∨
          ctx.qH t₁ u₂ ≤ R₂ ∨ ctx.qH t₁ t₂ ≤ R₂) :
    ctx.qH u₁ u₂ ≤ 2 * R₁ + R₂:=by
  rcases hc with h | h | h | h
  · omega
  · have:=ctx.qJ u₁ t₂ u₂;rw [ctx.qK t₂ u₂] at this;omega
  · have:=ctx.qJ u₁ t₁ u₂;omega
  · have:=ctx.qJ u₁ t₁ t₂;have:=ctx.qJ u₁ t₂ u₂
    rw [ctx.qK t₂ u₂] at *;omega
private lemma qct {keyMod : ℕ} (M : ℕ)
    (r : Qp G keyMod n hn sp.C) (b : Bool) (h : r.jx = !b) :
    rWt sp M { r with jx:=b } + (if b then 0 else M) =
      rWt sp M r + (if b then M else 0):=by
  unfold rWt;cases b <;> simp only [h,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,↓reduceIte] <;> omega
private lemma qe8 {keyMod : ℕ}
    (bd : Qd G keyMod n hn sp.C) (d : G)
    (hi : bd.isHead = false) (hf : bd.jH = some d) (hs : bd.upper.jx = false) :
    (bd.jI).jR d = bd:=by
  cases bd with | mk ih po fo up lo => cases up;simp_all [Qd.jR,Qd.jI]
private lemma qe9 {keyMod : ℕ}
    (bd : Qd G keyMod n hn sp.C) (d : G)
    (hi : bd.isHead = true) (hf : bd.jH = none) (hs : bd.upper.jx = true) :
    (bd.jR d).jI = bd:=by
  cases bd with | mk ih po fo up lo => cases up;simp_all [Qd.jR,Qd.jI]
private noncomputable def qdn (ctx : Qa G) {α : Type} {m : ℕ} [NeZero m]
    (proj : (G → Fin n) → G → Option α) (keyOf : α → Fin m) (J : ℕ)
    (x : G → Fin n) (u : G) : Fin m:=by
  classical
  let s:=(ctx.qD u J).filter (fun w => w ≠ u ∧ (proj x w).isSome)
  exact ∑ w ∈ s,Option.elim (proj x w) 0 keyOf
private lemma qdQ (ctx : Qa G) {α : Type} {m : ℕ} [NeZero m]
    (proj : (G → Fin n) → G → Option α) (keyOf : α → Fin m)
    (hsh : ∀ g x u,proj (shift g x) (g * u) = proj x u)
    (J : ℕ) (g : G) (x : G → Fin n) (u : G) :
    qdn ctx proj keyOf J (shift g x) (g * u) = qdn ctx proj keyOf J x u:=by
  classical
  unfold qdn
  refine sum_bij (fun w _ => g⁻¹ * w) ?_ (fun _ _ _ _ => mul_left_cancel) ?_ ?_
  · intro w hw;simp only [mem_filter] at hw ⊢
    refine ⟨(ctx.jZ g u (g⁻¹ * w) J).1 (by simpa [mul_assoc] using hw.1),
      fun h => hw.2.1 (by rw [← h];group),?_⟩
    have:=hsh g x (g⁻¹ * w);simp only [mul_inv_cancel_left] at this
    exact this ▸ hw.2.2
  · intro w hw;refine ⟨g * w,?_,by group⟩
    simp only [mem_filter] at hw ⊢
    exact ⟨(ctx.jZ g u w J).2 hw.1,fun h => hw.2.1 (mul_left_cancel h),
      (hsh g x w).symm ▸ hw.2.2⟩
  · intro w _;have:=hsh g x (g⁻¹ * w);simp only [mul_inv_cancel_left] at this;rw [this]
private lemma qdR (ctx : Qa G) {α : Type} {m : ℕ} [NeZero m]
    (proj : (G → Fin n) → G → Option α) (keyOf : α → Fin m) {J rad : ℕ}
    (hloc : ∀ x y u,(∀ g ∈ ctx.qD u rad,x g = y g) → proj x u = proj y u)
    {x y : G → Fin n} {u : G} (hxy : ∀ g ∈ ctx.qD u (J + rad),x g = y g) :
    qdn ctx proj keyOf J x u = qdn ctx proj keyOf J y u:=by
  classical
  unfold qdn
  have hpeq : ∀ w ∈ ctx.qD u J,proj x w = proj y w:=fun w hw =>
    hloc x y w fun g hg => hxy g (qdv ((ctx.qO _ _ _).1 hw) hg le_rfl)
  rw [Finset.filter_congr fun w hw => by rw [hpeq w hw]]
  exact sum_congr rfl fun w hw => by rw [hpeq w (mem_filter.1 hw).1]
private lemma qdK (ctx : Qa G) {α : Type} {m : ℕ} [NeZero m]
    (proj : (G → Fin n) → G → Option α) (keyOf : α → Fin m) (J : ℕ)
    {x y : G → Fin n} (h : ∀ w,proj x w = proj y w) (u : G) :
    qdn ctx proj keyOf J x u = qdn ctx proj keyOf J y u:=by
  classical simp only [qdn,h]
private lemma qbr (c : Fin sp.C) (x : G → Fin n) (u : G) :
    vF sp c x u = qdn ctx (jm sp c) (·.key) sp.J x u:=by
  classical unfold vF qdn
  exact sum_congr rfl fun w _ => by cases jm sp c x w <;> rfl
private lemma qaC (x : G → Fin n) (v : G) :
    js sp x v = qdn ctx (jo sp) (·.key) sp.J x v:=by
  classical unfold js qdn
  exact sum_congr rfl fun w _ => by cases jo sp x w <;> rfl
end Helpers
section ShiftLayer
variable {G : Type} [Group G] {ctx : Qa G} {n : ℕ} {hn : 2 ≤ n}
variable (sp : Qn ctx n hn)
def qbY {keyMod C : ℕ} (isFwd : Bool) (bd : Qd G keyMod n hn C) : Option G :=
  if isFwd then bd.jH else bd.jM
noncomputable def nb (isFwd : Bool) (x : G → Fin n) (v : G) : Option G:=by
  classical
  exact if sp.qA x v then
    match qbY isFwd (sp.qB x v) with
    | some δ =>
      let w:=v * δ
      if sp.qA x w ∧ qbY (!isFwd) (sp.qB x w) = some (w⁻¹ * v) then
        some w
      else none
    | none => none
  else none
lemma qe4 (isFwd : Bool) {x : G → Fin n} {v w : G} :
    nb sp isFwd x v = some w ↔ nb sp (!isFwd) x w = some v:=by
  classical
  have hdir : ∀ b a c,nb sp b x a = some c → nb sp (!b) x c = some a:=fun b a c h => by
    simp only [nb] at h;split_ifs at h with ha
    cases hf : qbY b (sp.qB x a) with
    | none => simp [hf] at h
    | some δ =>
      simp only [hf] at h;split_ifs at h with hc;cases h
      simp only [nb,hc.1,hc.2,show (a * δ) * ((a * δ)⁻¹ * a) = a by group,ha,
        Bool.not_not,hf,show a⁻¹ * (a * δ) = δ by group,and_self,↓reduceIte]
  exact ⟨hdir isFwd v w,fun h => by simpa [Bool.not_not] using hdir (!isFwd) w v h⟩
lemma qdP (isFwd : Bool) {x : G → Fin n} {v w : G}
    (h : nb sp isFwd x v = some w) : sp.qA x w:=by
  classical
  simp only [nb] at h;split_ifs at h with hv
  cases hf : qbY isFwd (sp.qB x v) with
  | none => simp [hf] at h
  | some δ => simp only [hf] at h;split_ifs at h with hw;cases h;exact hw.1
lemma qe5 (isFwd : Bool) {x : G → Fin n} {v w : G}
    (h : nb sp isFwd x v = some w) : ctx.qH v w ≤ sp.D:=by
  classical
  simp only [nb] at h;split_ifs at h with hv
  cases hf : qbY isFwd (sp.qB x v) with
  | none => simp [hf] at h
  | some δ =>
    simp only [hf] at h;split_ifs at h with hw;cases h;rw [ctx.vj]
    have hval:=sp.jn x v hv
    cases isFwd
    · exact (hval.1 δ hf).2
    · exact (hval.2.1 δ hf).2
lemma qeV (isFwd : Bool) (g : G) (x : G → Fin n) (v : G) :
    nb sp isFwd (shift g x) (g * v) = (nb sp isFwd x v).map (g * ·):=by
  classical
  simp only [nb,sp.vA,sp.vB]
  split_ifs with hv
  · cases hf : qbY isFwd (sp.qB x v) with
    | none => rfl
    | some δ =>
      have hm : g * v * δ = g * (v * δ):=by group
      have hi : (g * (v * δ))⁻¹ * (g * v) = (v * δ)⁻¹ * v:=by group
      simp only [hm,hi,sp.vA,sp.vB]
      split_ifs <;> rfl
  · rfl
lemma qeW (isFwd : Bool) {x y : G → Fin n} {v : G}
    (hxy : ∀ g ∈ ctx.qD v (sp.D + 20 * sp.R),x g = y g) :
    nb sp isFwd x v = nb sp isFwd y v:=by
  classical
  have hfb:=sp.jJ x y v fun g hg => hxy g (ctx.jl v (by omega) hg)
  have hdec:=sp.jL x y v fun g hg => hxy g (ctx.jl v (by omega) hg)
  simp only [nb,hfb,hdec]
  split_ifs with hv
  · cases hf : qbY isFwd (sp.qB y v) with
    | none => rfl
    | some δ =>
      have hδ : ctx.qH 1 δ ≤ sp.D:=by
        have hval:=sp.jn y v hv
        cases isFwd
        · exact (hval.1 δ hf).2
        · exact (hval.2.1 δ hf).2
      have hxy_w : ∀ g ∈ ctx.qD (v * δ) (20 * sp.R),x g = y g:=fun g hg =>
        hxy g (qdv (by rwa [ctx.vj]) hg le_rfl)
      simp only [sp.jJ x y (v * δ) hxy_w,
        sp.jL x y (v * δ) fun g hg => hxy_w g (ctx.jl _ (by omega) hg)]
  · rfl
lemma qeX (isFwd : Bool) {x y : G → Fin n}
    (hfb : ∀ v,sp.qA x v ↔ sp.qA y v)
    (hsh : ∀ v,sp.qA y v →
      (sp.qB x v).jM = (sp.qB y v).jM ∧
      (sp.qB x v).jH = (sp.qB y v).jH) (v : G) :
    nb sp isFwd x v = nb sp isFwd y v:=by
  classical
  have hoff : ∀ w,sp.qA y w → ∀ b,
      qbY b (sp.qB x w) = qbY b (sp.qB y w):=fun w hw b => by
    cases b <;> simp [qbY,(hsh w hw).1,(hsh w hw).2]
  simp only [nb,hfb v];split_ifs with hv
  · rw [hoff v hv isFwd]
    cases hf : qbY isFwd (sp.qB y v) with
    | none => rfl
    | some δ =>
      simp only [hfb (v * δ)]
      by_cases hw : sp.qA y (v * δ)
      · simp only [hw,hoff (v * δ) hw (!isFwd)]
      · simp [hw]
  · rfl
def qbI : Track → Track
  | .upper => .lower
  | .lower => .upper
def v8 (dir : Bool) : Track → Bool
  | .upper => !dir
  | .lower => dir
noncomputable def sl (dir : Bool) (x : G → Fin n) (s : G × Track) : G × Track :=
  match nb sp (v8 dir s.2) x s.1 with
  | some u => (u,s.2)
  | none => (s.1,qbI s.2)
lemma qed (dir : Bool) (x : G → Fin n) (s : G × Track) :
    sl sp (!dir) x (sl sp dir x s) = s:=by
  rcases s with ⟨v,tr⟩
  cases h : nb sp (v8 dir tr) x v with
  | some u =>
    have hb : v8 (!dir) tr = !v8 dir tr:=by cases dir <;> cases tr <;> rfl
    simp [sl,h,hb,(qe4 sp (v8 dir tr)).1 h]
  | none =>
    have hb : v8 (!dir) (qbI tr) = v8 dir tr:=by cases dir <;> cases tr <;> rfl
    have hf : qbI (qbI tr) = tr:=by cases tr <;> rfl
    simp [sl,h,hb,hf]
lemma qaG (dir : Bool) {x : G → Fin n} {s : G × Track}
    (hs : sp.qA x s.1) : sp.qA x (sl sp dir x s).1:=by
  unfold sl;cases h : nb sp (v8 dir s.2) x s.1 with
  | none => exact hs
  | some u => exact qdP sp (v8 dir s.2) h
lemma qei (dir : Bool) (g : G) (x : G → Fin n) (v : G) (tr : Track) :
    sl sp dir (shift g x) (g * v,tr) =
      (g * (sl sp dir x (v,tr)).1,(sl sp dir x (v,tr)).2):=by
  simp only [sl,qeV];cases nb sp (v8 dir tr) x v <;> rfl
lemma qej (dir : Bool) {x y : G → Fin n} {v : G} {tr : Track}
    (hxy : ∀ g ∈ ctx.qD v (sp.D + 20 * sp.R),x g = y g) :
    sl sp dir x (v,tr) = sl sp dir y (v,tr):=by
  simp only [sl,qeW sp (v8 dir tr) hxy]
lemma qe3 (dir : Bool) (x : G → Fin n) (v : G) (tr : Track) :
    ctx.qH v (sl sp dir x (v,tr)).1 ≤ sp.D:=by
  unfold sl;cases h : nb sp (v8 dir tr) x v with
  | none => simp [ctx.vf]
  | some u => exact qe5 sp (v8 dir tr) h
lemma qdb (dir : Bool) {x y : G → Fin n}
    (hfb : ∀ v,sp.qA x v ↔ sp.qA y v)
    (hsh : ∀ v,sp.qA y v →
      (sp.qB x v).jM = (sp.qB y v).jM ∧
      (sp.qB x v).jH = (sp.qB y v).jH) (s : G × Track) :
    sl sp dir x s = sl sp dir y s:=by
  simp only [sl,qeX sp (v8 dir s.2) hfb hsh]
noncomputable def nbd (dir : Bool) (x : G → Fin n) (v : G) :
    Qd G (ctx.b (2 * sp.J) + 1) n hn sp.C :=
  let su:=sl sp dir x (v,.upper)
  let s₀:=sl sp dir x (v,.lower)
  (sp.qB x v).qaE (vl sp x su.1 su.2) (vl sp x s₀.1 s₀.2)
lemma qck {x : G → Fin n} {v : G} (hv : sp.qA x v) (tr : Track) :
    Qi ctx (sp.D / 2) sp.D (vl sp x v tr).jk ∧
    (∀ c : Fin sp.C,Qi ctx 0 sp.L ((vl sp x v tr).exch c).instr):=by
  have h:=sp.jn x v hv
  cases tr
  · exact ⟨h.2.2.1,h.2.2.2.2.1⟩
  · exact ⟨h.2.2.2.1,h.2.2.2.2.2⟩
lemma qdl (dir : Bool) {x : G → Fin n} {v : G} (hv : sp.qA x v) :
    (nbd sp dir x v).Valid ctx sp.D sp.L:=by
  have hv':=sp.jn x v hv
  have hu:=qck sp (qaG sp dir hv (s:=(v,.upper)))
    (sl sp dir x (v,.upper)).2
  have hl:=qck sp (qaG sp dir hv (s:=(v,.lower)))
    (sl sp dir x (v,.lower)).2
  exact ⟨hv'.1,hv'.2.1,hu.1,hl.1,hu.2,hl.2⟩
lemma qeM (dir : Bool) (g : G) (x : G → Fin n) (v : G) :
    nbd sp dir (shift g x) (g * v) = nbd sp dir x v:=by
  simp only [nbd,qei sp dir g x v .upper,qei sp dir g x v .lower,
    vl,sp.vB]
lemma qd8 (dir : Bool) {x y : G → Fin n} {v : G}
    (hxy : ∀ g ∈ ctx.qD v (sp.D + 20 * sp.R),x g = y g) :
    nbd sp dir x v = nbd sp dir y v:=by
  have hread : ∀ tr : Track,
      vl sp x (sl sp dir y (v,tr)).1 (sl sp dir y (v,tr)).2 =
      vl sp y (sl sp dir y (v,tr)).1 (sl sp dir y (v,tr)).2:=fun tr => by
    have hd:=qe3 sp dir y v tr
    have hdec:=sp.jL x y (sl sp dir y (v,tr)).1 fun g hg =>
      hxy g (qdv hd hg (by omega))
    simp [vl,hdec]
  simp only [nbd,qej sp dir (tr:=.upper) hxy,
    qej sp dir (tr:=.lower) hxy,
    sp.jL x y v fun g hg => hxy g (ctx.jl v (by omega) hg),hread]
noncomputable def ss (dir : Bool) (x : G → Fin n) (g : G) : Fin n:=by
  classical
  exact if h : ∃ v : G,sp.qA x v ∧ g ∈ ctx.qD v sp.R then
    sp.qT x h.choose (nbd sp dir x h.choose) g
  else x g
lemma qaF (dir : Bool) {x : G → Fin n} {v g : G}
    (hv : sp.qA x v) (hg : g ∈ ctx.qD v sp.R) :
    ss sp dir x g = sp.qT x v (nbd sp dir x v) g:=by
  classical
  have hex : ∃ w,sp.qA x w ∧ g ∈ ctx.qD w sp.R:=⟨v,hv,hg⟩
  simp only [ss,hex,↓reduceDIte]
  have heq : hex.choose = v:=by
    by_contra hne
    exact Finset.disjoint_left.1
      (qdM sp hex.choose_spec.1 hv hne) hex.choose_spec.2 hg
  rw [heq]
lemma vV (dir : Bool) {x : G → Fin n} {g : G}
    (h : ∀ v,sp.qA x v → g ∉ ctx.qD v sp.R) :
    ss sp dir x g = x g:=by
  classical
  simp [ss,show ¬ ∃ v,sp.qA x v ∧ g ∈ ctx.qD v sp.R from
    fun ⟨v,hv,hg⟩ => h v hv hg]
lemma qeQ (dir : Bool) (g : G) (x : G → Fin n) :
    ss sp dir (shift g x) = shift g (ss sp dir x):=by
  funext h
  by_cases hex : ∃ v,sp.qA x v ∧ g⁻¹ * h ∈ ctx.qD v sp.R
  · obtain ⟨v,hv,hg⟩:=hex
    have hgh : h ∈ ctx.qD (g * v) sp.R:=by
      simpa [mul_assoc] using (ctx.jZ g v (g⁻¹ * h) sp.R).2 hg
    rw [qaF sp dir ((sp.vA g x v).2 hv) hgh,
      qeM,sp.qbi]
    change shift g (sp.qT x v (nbd sp dir x v)) h =
      ss sp dir x (g⁻¹ * h)
    rw [shift,qaF sp dir hv hg]
  · rw [vV sp dir fun w hw hh => hex ⟨g⁻¹ * w,
        (sp.vA g x (g⁻¹ * w)).1 (by simpa [mul_assoc] using hw),
        (ctx.jZ g (g⁻¹ * w) (g⁻¹ * h) sp.R).1 (by simpa [mul_assoc] using hh)⟩]
    change x (g⁻¹ * h) = ss sp dir x (g⁻¹ * h)
    exact (vV sp dir fun v hv hg => hex ⟨v,hv,hg⟩).symm
lemma qe2 (dir : Bool) : ss sp dir (qS hn) = qS hn :=
  funext fun _ => vV sp dir fun v hv => absurd hv (vd sp v)
lemma qeR (dir : Bool) : Qh ctx (ss sp dir) (2 * sp.D):=by
  have hR_lt:=VS sp
  intro x y g hxy
  have hfn : ∀ v,g ∈ ctx.qD v sp.R → (sp.qA x v ↔ sp.qA y v) :=
    fun v hg => sp.jJ x y v fun u hu =>
      hxy u (qeY ((ctx.qO v g sp.R).1 hg) hu (by omega))
  by_cases hex : ∃ v,sp.qA x v ∧ g ∈ ctx.qD v sp.R
  · obtain ⟨v,hvx,hg⟩:=hex
    have hvy:=(hfn v hg).1 hvx
    rw [qaF sp dir hvx hg,qaF sp dir hvy hg,
      qd8 sp dir fun u hu =>
        hxy u (qeY ((ctx.qO v g sp.R).1 hg) hu (by omega))]
    exact qbK sp hvx hvy (qdl sp dir hvy) g hg
  · rw [vV sp dir fun v hv hg => hex ⟨v,hv,hg⟩,
      vV sp dir fun v hv hg => hex ⟨v,(hfn v hg).2 hv,hg⟩]
    exact hxy g (ctx.vr g _)
lemma qcj (dir : Bool) : QH sp (ss sp dir):=by
  intro x y Keep hxy qc2 g hg
  have hag : ∀ v ∈ Keep,(sp.qA x v ∨ sp.qA y v) →
      ∀ u ∈ ctx.qD v (sp.D + 20 * sp.R),x u = y u:=fun v hv hfv u hu =>
    hxy u fun w hfw hw huw => by
      have hs:=qc2 v w hfv hfw hv hw;rw [ctx.qO] at hu huw
      have:=ctx.qJ v u w;rw [ctx.qK u w] at this;omega
  have hfb_k : ∀ v ∈ Keep,(sp.qA x v ∨ sp.qA y v) →
      (sp.qA x v ↔ sp.qA y v):=fun v hv hfv =>
    sp.jJ x y v fun u hu => hag v hv hfv u (ctx.jl v (by omega) hu)
  by_cases hex : ∃ v,sp.qA x v ∧ g ∈ ctx.qD v sp.R
  · obtain ⟨v,hvx,hgv⟩:=hex
    have hvK : v ∈ Keep:=by by_contra h;exact hg v (Or.inl hvx) h hgv
    have hvy:=(hfb_k v hvK (Or.inl hvx)).1 hvx
    rw [qaF sp dir hvx hgv,qaF sp dir hvy hgv,
      qd8 sp dir (hag v hvK (Or.inl hvx))]
    exact qbK sp hvx hvy (qdl sp dir hvy) g hgv
  · rw [vV sp dir fun v hv hgv => hex ⟨v,hv,hgv⟩,
      vV sp dir fun v hv hgv => by
        have hvK : v ∈ Keep:=by by_contra h;exact hg v (Or.inr hv) h hgv
        exact hex ⟨v,(hfb_k v hvK (Or.inr hv)).2 hv,hgv⟩]
    exact hxy g hg
private noncomputable def fSh (dir : Bool) (x₀ : G → Fin n) (l : List G) : G → Fin n :=
  l.foldr (fun v z => sp.qT z v (nbd sp dir x₀ v)) x₀
private lemma qeO (dir : Bool) (x₀ : G → Fin n) (l : List G)
    (hnd : l.Nodup) (hfb : ∀ v ∈ l,sp.qA x₀ v) :
    let y:=fSh sp dir x₀ l
    (∀ w,sp.qA y w ↔ sp.qA x₀ w) ∧
    (∀ w,sp.jE y w ↔ sp.jE x₀ w) ∧
    (∀ v ∈ l,sp.qB y v = nbd sp dir x₀ v) ∧
    (∀ v ∈ l,∀ g ∈ ctx.qD v sp.R,y g = sp.qT x₀ v (nbd sp dir x₀ v) g) ∧
    (∀ g,(∀ v ∈ l,g ∉ ctx.qD v sp.R) → y g = x₀ g):=by
  induction l with
  | nil => simp [fSh]
  | cons v l ih =>
    obtain ⟨hvn,hlnd⟩:=List.nodup_cons.1 hnd
    have hvf:=hfb v List.mem_cons_self
    have hlf : ∀ u ∈ l,sp.qA x₀ u:=fun u hu => hfb u (List.mem_cons_of_mem v hu)
    obtain ⟨ihf,ihs,ihd,ihb,iho⟩:=ih hlnd hlf
    set z:=fSh sp dir x₀ l;set bd:=nbd sp dir x₀ v
    have hval:=qdl sp dir hvf;have hzv:=(ihf v).2 hvf
    have hne : ∀ u ∈ l,u ≠ v:=fun u hu h => hvn (h ▸ hu)
    classical
    refine ⟨fun w => by
        by_cases hwv : w = v
        · subst hwv;exact iff_of_true (sp.jC z w bd hzv hval) hvf
        · exact (sp.vk z v bd w hzv hval hwv).trans (ihf w),
      fun w => (sp.vh z v bd w hzv hval).trans (ihs w),
      fun u hu => by
        rcases List.mem_cons.1 hu with rfl | hul
        · exact sp.jD z u bd hzv hval
        · exact (sp.va z v bd u hzv hval ((ihf u).2 (hlf u hul)) (hne u hul)).trans (ihd u hul),
      fun u hu g hg => by
        rcases List.mem_cons.1 hu with rfl | hul
        · exact qbK sp hzv hvf hval g hg
        · exact (sp.jt z v bd g (Finset.disjoint_left.1
            (qdM sp (hlf u hul) hvf (hne u hul)) hg)).trans (ihb u hul g hg),
      fun g hg => (sp.jt z v bd g (hg v List.mem_cons_self)).trans
        (iho g fun u hu => hg u (List.mem_cons_of_mem v hu))⟩
private lemma qcY (dir : Bool) (x : G → Fin n) (u : G) :
    let F:=(ctx.qD u (21 * sp.R)).filter (fun v =>
      @decide (sp.qA x v) (Classical.propDecidable _))
    let y:=fSh sp dir x F.toList
    (∀ g ∈ ctx.qD u (20 * sp.R),ss sp dir x g = y g) ∧
    (∀ w,sp.qA y w ↔ sp.qA x w) ∧
    (∀ w,sp.jE y w ↔ sp.jE x w) ∧
    (∀ v ∈ F.toList,sp.qB y v = nbd sp dir x v):=by
  classical
  intro F y
  have hfb : ∀ v ∈ F.toList,sp.qA x v:=fun v hv => by
    rw [mem_toList,mem_filter] at hv;exact of_decide_eq_true hv.2
  have hp:=qeO sp dir x F.toList (nodup_toList F) hfb
  refine ⟨fun g hg => ?_,hp.1,hp.2.1,hp.2.2.1⟩
  by_cases hex : ∃ v,sp.qA x v ∧ g ∈ ctx.qD v sp.R
  · obtain ⟨v,hv,hgv⟩:=hex
    have hmem : v ∈ F.toList:=by
      rw [mem_toList,mem_filter,decide_eq_true_eq]
      exact ⟨by rw [ctx.qO] at hg hgv ⊢;have:=ctx.qJ u g v
                rw [ctx.qK g v] at this;omega,hv⟩
    rw [qaF sp dir hv hgv];exact (hp.2.2.2.1 v hmem g hgv).symm
  · have hno : ∀ v,sp.qA x v → g ∉ ctx.qD v sp.R:=fun v hv hgv => hex ⟨v,hv,hgv⟩
    rw [vV sp dir hno];exact (hp.2.2.2.2 g fun v hv => hno v (hfb v hv)).symm
lemma qaq (dir : Bool) (x : G → Fin n) (u : G) :
    sp.qA (ss sp dir x) u ↔ sp.qA x u:=by
  have ⟨h1,h2,_,_⟩:=qcY sp dir x u
  rw [sp.jJ _ _ u h1];exact h2 u
lemma qeJ (dir : Bool) (x : G → Fin n) (u : G) :
    sp.jE (ss sp dir x) u ↔ sp.jE x u:=by
  have ⟨h1,_,h3,_⟩:=qcY sp dir x u
  have hr:=vv sp
  rw [sp.qaO _ _ u fun g hg => h1 g (ctx.jl u (by omega) hg)];exact h3 u
lemma vK (dir : Bool) {x : G → Fin n} {v : G} (hv : sp.qA x v) :
    sp.qB (ss sp dir x) v = nbd sp dir x v:=by
  classical
  have ⟨h1,_,_,h4⟩:=qcY sp dir x v
  rw [sp.jL _ _ v fun g hg => h1 g (ctx.jl v (by omega) hg)]
  exact h4 v (by rw [mem_toList,mem_filter,decide_eq_true_eq]
                 exact ⟨ctx.vr v _,hv⟩)
lemma qfa (dir : Bool) (x : G → Fin n) :
    ss sp (!dir) (ss sp dir x) = x:=by
  set y:=ss sp dir x
  have hfb:=qaq sp dir x
  have hsh : ∀ v,sp.qA x v →
      (sp.qB y v).jM = (sp.qB x v).jM ∧
      (sp.qB y v).jH = (sp.qB x v).jH:=fun v hv => by
    rw [vK sp dir hv];exact ⟨rfl,rfl⟩
  have hrt : ∀ v,sp.qA x v → ∀ tr,
      vl sp y (sl sp (!dir) y (v,tr)).1 (sl sp (!dir) y (v,tr)).2 =
      vl sp x v tr:=fun v hv tr => by
    rw [qdb sp (!dir) hfb hsh (v,tr)]
    have hinv : sl sp dir x (sl sp (!dir) x (v,tr)) = (v,tr):=by
      simpa [Bool.not_not] using qed sp (!dir) x (v,tr)
    have hdec:=vK sp dir (qaG sp (!dir) hv (s:=(v,tr)))
    rcases hss : sl sp (!dir) x (v,tr) with ⟨u,tr'⟩
    rw [hss] at hdec hinv
    dsimp only at hdec
    cases tr' <;> rw [vl,hdec] <;> dsimp only [nbd,Qd.qaE] <;>
      rw [hinv]
  funext g
  by_cases hex : ∃ v,sp.qA x v ∧ g ∈ ctx.qD v sp.R
  · obtain ⟨v,hvx,hg⟩:=hex
    have hvy:=(hfb v).2 hvx
    have hnew : nbd sp (!dir) y v = sp.qB x v:=by
      dsimp only [nbd]
      rw [hrt v hvx .upper,hrt v hvx .lower,vK sp dir hvx]
      change (sp.qB x v).qaE (sp.qB x v).upper (sp.qB x v).lower = _
      cases sp.qB x v;rfl
    rw [qaF sp (!dir) hvy hg,hnew]
    exact sp.vS _ _ v
      (sp.jC y v _ hvy (sp.jn x v hvx)) hvx
      (sp.jD y v _ hvy (sp.jn x v hvx)) g hg
  · rw [vV sp (!dir) fun v hv hg => hex ⟨v,(hfb v).1 hv,hg⟩,
      vV sp dir fun v hv hg => hex ⟨v,hv,hg⟩]
lemma qbW (dir : Bool) : Qe hn (ss sp dir):=by
  classical
  intro x hx
  have hfin:=qa0 hx (fun _ hu _ hv => qdM sp hu hv)
    (fun _ hu => qeE sp hu)
  let S:=hfin.toFinset
  have hS : ∀ v,v ∈ S ↔ sp.qA x v:=fun _ => hfin.mem_toFinset
  have hdj : (S : Set G).PairwiseDisjoint (fun v => ctx.qD v sp.R) :=
    fun u hu v hv => qdM sp ((hS u).1 hu) ((hS v).1 hv)
  have hout : ∀ g,g ∉ S.biUnion (fun v => ctx.qD v sp.R) → ss sp dir x g = x g :=
    fun g hg => vV sp dir fun v hv hgv => hg (mem_biUnion.2 ⟨v,(hS v).2 hv,hgv⟩)
  refine ⟨v1 hx hout,qea hx hout ?_⟩
  rw [qa6 S _ hdj,qa6 S _ hdj]
  have hsum : ∀ z,(∀ v ∈ S,sp.qA z v) →
      ∑ v ∈ S,vR hn (ctx.qD v sp.R) z =
      ∑ _v ∈ S,sp.M + ∑ p ∈ S ×ˢ ({.upper,.lower} : Finset Track),rWt sp sp.M (vl sp z p.1 p.2) :=
    fun z hz => by
      have h1 : ∀ v ∈ S,vR hn (ctx.qD v sp.R) z =
          sp.M + (rWt sp sp.M (vl sp z v .upper) + rWt sp sp.M (vl sp z v .lower)) :=
        fun v hv => by rw [qd9 sp (hz v hv)];simp only [vl,add_assoc]
      rw [sum_congr rfl h1,sum_add_distrib,sum_product]
      exact congrArg (∑ _v ∈ S,sp.M + ·) (sum_congr rfl fun v _ => by
        dsimp only;rw [sum_pair (by decide : (Track.upper : Track) ≠ .lower)])
  rw [hsum _ fun v hv => (qaq sp dir x v).2 ((hS v).1 hv),hsum x fun v hv => (hS v).1 hv]
  congr 1
  exact sum_bij (fun p _ => sl sp dir x p)
    (fun p hp => by rw [mem_product] at hp ⊢;exact ⟨(hS _).2 (qaG sp dir ((hS _).1 hp.1)),by cases (sl sp dir x p).2 <;> simp⟩)
    (fun _ _ _ _ h => by have:=congrArg (sl sp (!dir) x) h;rwa [qed,qed] at this)
    (fun q hq => ⟨sl sp (!dir) x q,by rw [mem_product] at hq ⊢;exact ⟨(hS _).2 (qaG sp (!dir) ((hS _).1 hq.1)),by cases (sl sp (!dir) x q).2 <;> simp⟩,by simpa using qed sp (!dir) x q⟩)
    (fun ⟨v,tr⟩ hp => by have hd:=vK sp dir ((hS v).1 (mem_product.1 hp).1);cases tr <;> (simp only [vl];rw [hd];rfl))
lemma qau (dir : Bool) {x : G → Fin n} {v : G} (hv : sp.qA x v) :
    (sp.qB (ss sp dir x) v).isHead = (sp.qB x v).isHead ∧
    (sp.qB (ss sp dir x) v).jM = (sp.qB x v).jM ∧
    (sp.qB (ss sp dir x) v).jH = (sp.qB x v).jH:=by
  rw [vK sp dir hv];exact ⟨rfl,rfl,rfl⟩
lemma qd1 (dir : Bool) {x : G → Fin n} {chain : ℤ → G} {p m : ℤ}
    (hc : qaD sp x chain p) :
    qI sp (ss sp dir x) chain p m = qI sp x chain p (if dir then m + 1 else m - 1):=by
  classical
  have hnb : ∀ i,p ≤ i → nb sp false x (chain i) = some (chain (i + 1)) ∧
      nb sp true x (chain i) = if i = p then none else some (chain (i - 1)):=fun i hi =>
    ⟨by simp [nb,qbY,hc.2.1 i hi,hc.2.2.2.1 i hi,hc.2.1 (i + 1) (by omega),
          hc.2.2.2.2 (i + 1) (by omega),show i + 1 ≠ p by omega,show i + 1 - 1 = i by omega,
          show chain i * ((chain i)⁻¹ * chain (i + 1)) = chain (i + 1) by group],
      by by_cases hip : i = p
         · subst hip;simp [nb,qbY,hc.2.1 i hi,hc.2.2.2.2 i hi]
         · simp [nb,qbY,hc.2.1 i hi,hc.2.2.2.2 i hi,hip,hc.2.1 (i - 1) (by omega),
             hc.2.2.2.1 (i - 1) (by omega),show i - 1 + 1 = i by omega,
             show chain i * ((chain i)⁻¹ * chain (i - 1)) = chain (i - 1) by group]⟩
  cases dir <;> by_cases hm : 0 ≤ m
  · have hd:=vK sp false (hc.2.1 (p + m) (by omega))
    simp only [qI,qbn,hm,Bool.false_eq_true,↓reduceIte,vl,hd,nbd,
      Qd.qaE,sl,v8,Bool.not_false]
    by_cases h0 : m = 0
    · subst h0;rw [add_zero];simp [(hnb p le_rfl).2,qbI]
    · rw [(hnb (p + m) (by omega)).2,if_neg (by omega),show p + m - 1 = p + (m - 1) by omega]
      simp [show 1 ≤ m by omega]
  · have hd:=vK sp false (hc.2.1 (p + (-1 - m)) (by omega))
    simp only [qI,qbn,hm,Bool.false_eq_true,show ¬ 0 ≤ m - 1 by omega,↓reduceIte,
      vl,hd,nbd,Qd.qaE,sl,v8,(hnb (p + (-1 - m)) (by omega)).1,
      show p + (-1 - m) + 1 = p + (-1 - (m - 1)) by omega]
  · have hd:=vK sp true (hc.2.1 (p + m) (by omega))
    simp only [qI,qbn,hm,show 0 ≤ m + 1 by omega,↓reduceIte,vl,hd,nbd,
      Qd.qaE,sl,v8,Bool.not_true,(hnb (p + m) (by omega)).1,
      show p + m + 1 = p + (m + 1) by omega]
  · have hd:=vK sp true (hc.2.1 (p + (-1 - m)) (by omega))
    simp only [qI,qbn,hm,↓reduceIte,vl,hd,nbd,Qd.qaE,
      sl,v8]
    by_cases h1 : m = -1
    · subst h1;simp only [sub_neg_eq_add,show (-1 : ℤ) + 1 = 0 by omega,add_zero]
      simp [(hnb p le_rfl).2,qbI]
    · rw [(hnb (p + (-1 - m)) (by omega)).2,if_neg (by omega),
        show p + (-1 - m) - 1 = p + (-1 - (m + 1)) by omega]
      simp [show ¬ 0 ≤ m + 1 by omega]
private lemma qda (dir : Bool) (k : ℕ) {x : G → Fin n}
    {chain : ℤ → G} {p : ℤ} (hc : qaD sp x chain p) :
    qaD sp ((ss sp dir)^[k] x) chain p:=by
  induction k with
  | zero => exact hc
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨ih.1,fun i hi => (qaq sp dir _ _).2 (ih.2.1 i hi),
      fun i hi => (qau sp dir (ih.2.1 i hi)).1.trans (ih.2.2.1 i hi),
      fun i hi => (qau sp dir (ih.2.1 i hi)).2.1.trans (ih.2.2.2.1 i hi),
      fun i hi => (qau sp dir (ih.2.1 i hi)).2.2.trans (ih.2.2.2.2 i hi)⟩
private lemma qcS (dir : Bool) (k : ℕ) {x : G → Fin n} {chain : ℤ → G}
    {p m : ℤ} (hc : qaD sp x chain p) :
    qI sp ((ss sp dir)^[k] x) chain p m =
      qI sp x chain p (if dir then m + k else m - k):=by
  induction k generalizing m with
  | zero => cases dir <;> simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',
      qd1 sp dir (qda sp dir k hc),ih]
    cases dir <;> simp only [Bool.false_eq_true,↓reduceIte] <;> congr 1 <;> push_cast <;> ring
private lemma qal (dir : Bool) (k : ℕ) (x : G → Fin n) (v : G) :
    sp.qA ((ss sp dir)^[k] x) v ↔ sp.qA x v:=by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',qaq,ih]
private lemma qcs (dir : Bool) (k : ℕ) (x : G → Fin n) (v : G) :
    sp.jE ((ss sp dir)^[k] x) v ↔ sp.jE x v:=by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',qeJ,ih]
private lemma qci (dir : Bool) (k : ℕ) {x : G → Fin n} {g : G}
    (hg : ∀ v,sp.qA x v → g ∉ ctx.qD v sp.R) :
    (ss sp dir)^[k] x g = x g:=by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',vV sp dir fun v hv =>
      hg v ((qal sp dir k x v).1 hv),ih]
private lemma qcR (dir : Bool) (k : ℕ) {x : G → Fin n} {v : G}
    (hv : sp.qA x v) :
    (sp.qB ((ss sp dir)^[k] x) v).isHead = (sp.qB x v).isHead ∧
    (sp.qB ((ss sp dir)^[k] x) v).jM = (sp.qB x v).jM ∧
    (sp.qB ((ss sp dir)^[k] x) v).jH = (sp.qB x v).jH:=by
  induction k with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h:=qau sp dir ((qal sp dir k x v).2 hv)
    exact ⟨h.1.trans ih.1,h.2.1.trans ih.2.1,h.2.2.trans ih.2.2⟩
private lemma qdr (dir : Bool) (k : ℕ) (x : G → Fin n) :
    (ss sp (!dir))^[k] ((ss sp dir)^[k] x) = x:=by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply,ih,qfa]
private lemma qcQ (dir : Bool) (k : ℕ) (g : G) (x : G → Fin n) :
    (ss sp dir)^[k] (shift g x) = shift g ((ss sp dir)^[k] x):=by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply,Function.iterate_succ_apply,qeQ,ih]
private lemma qc9 (dir : Bool) (k : ℕ) :
    (ss sp dir)^[k] (qS hn) = qS hn:=by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply,qe2,ih]
end ShiftLayer
structure Q6 (G : Type) [Group G] (ctx : Qa G) {n : ℕ} (hn : 2 ≤ n) where
  α : Type
  proj : (G → Fin n) → G → Option α
  v5 : (G → Fin n) → G → G → Prop
  pat : (G → Fin n) → G → G → Prop
  qaI : G → G → G → G → Prop
  τ : (G → Fin n) → G → G → (G → Fin n)
  sup : G → G → Finset G
  qa3 : ℕ
  qav : ℕ
  qbt : ℕ
  qad : ℕ
  qcE : ℕ
  qcB : ℕ
  qbF : ℕ
  qc2 : 2 * (qad + qav + qa3) < qcB
  qc3 : 2 * qa3 + qav ≤ qad
  qaw : ∀ x y u,(∀ g ∈ ctx.qD u qa3,x g = y g) → proj x u = proj y u
  qaB : ∀ x u t₁ t₂,v5 x u t₁ → v5 x u t₂ → t₁ = t₂
  qa4 : ∀ x y,(∀ w,proj x w = proj y w) → ∀ u t,v5 x u t ↔ v5 y u t
  qaM : ∀ g x u t,v5 (shift g x) (g * u) (g * t) ↔ v5 x u t
  qcv : ∀ u t,¬ v5 (qS hn) u t
  qbD : ∀ x y u t,(∀ g ∈ ctx.qD u qcE,x g = y g) → (v5 x u t ↔ v5 y u t)
  qbX : ∀ x u t,v5 x u t → ctx.qH u t ≤ qbt
  qcw : ∀ x u t,v5 x u t → ∃ q ∈ ctx.qD u qav,x q ≠ ⟨0,by omega⟩
  qcD : ∀ g x u t,pat (shift g x) (g * u) (g * t) ↔ pat x u t
  qb3 : ∀ x y u t,(∀ g,(g ∈ ctx.qD u qad ∨ g ∈ ctx.qD t qad) → x g = y g) →
    (pat x u t ↔ pat y u t)
  qa9 : ∀ g u₁ t₁ u₂ t₂,
    qaI (g * u₁) (g * t₁) (g * u₂) (g * t₂) ↔ qaI u₁ t₁ u₂ t₂
  qbR : ∀ x u₁ t₁ u₂ t₂,v5 x u₁ t₁ → v5 x u₂ t₂ →
    qaI u₁ t₁ u₂ t₂ → ctx.qH u₁ u₂ ≤ qbF
  qbE : ∀ u₁ t₁ u₂ t₂,¬ qaI u₁ t₁ u₂ t₂ →
    ∀ a b,(a = u₁ ∨ a = t₁) → (b = u₂ ∨ b = t₂) → qcB < ctx.qH a b
  qcA : ∀ g u t h,g * h ∈ sup (g * u) (g * t) ↔ h ∈ sup u t
  qbk : ∀ u t g,g ∈ sup u t → ctx.qH u g ≤ qav ∨ ctx.qH t g ≤ qav
  qbm : ∀ g x u,proj (shift g x) (g * u) = proj x u
  τ_outside : ∀ x u t g,g ∉ sup u t → τ x u t g = x g
  τ_shift : ∀ g x u t,τ (shift g x) (g * u) (g * t) = shift g (τ x u t)
  τ_local : ∀ x y u t g,v5 x u t →
    (∀ h,(h ∈ ctx.qD u qad ∨ h ∈ ctx.qD t qad) → x h = y h) →
    g ∈ sup u t → τ x u t g = τ y u t g
  τ_pat_inv : ∀ x u t,v5 x u t → pat x u t → pat (τ x u t) u t
  τ_involutive : ∀ x u t,v5 x u t → pat x u t → ∀ g ∈ sup u t,τ (τ x u t) u t g = x g
  τ_live_eq : ∀ x u t,v5 x u t → pat x u t →
    vR hn (sup u t) (τ x u t) = vR hn (sup u t) x
namespace Q6
variable {G : Type} [Group G] {ctx : Qa G} {n : ℕ} {hn : 2 ≤ n}
variable (sel : Q6 G ctx hn)
def survivor (x : G → Fin n) (u t : G) : Prop :=
  sel.v5 x u t ∧ sel.pat x u t ∧
  (∀ u' t',u' ≠ u → sel.v5 x u' t' → ¬ sel.qaI u t u' t') ∧
  (∀ w,sel.proj (sel.τ x u t) w = sel.proj x w)
private lemma qeS {u₁ t₁ u₂ t₂ a g : G} {ra : ℕ}
    (hnc : ¬ sel.qaI u₁ t₁ u₂ t₂) (ha : ctx.qH u₁ a ≤ ra ∨ ctx.qH t₁ a ≤ ra)
    (hg : g ∈ sel.sup u₂ t₂) (hbound : ra + sel.qav < sel.qcB) :
    sel.qcB - ra - sel.qav < ctx.qH a g:=by
  obtain ⟨e₁,he₁,h1⟩ : ∃ e₁,(e₁ = u₁ ∨ e₁ = t₁) ∧ ctx.qH e₁ a ≤ ra :=
    ha.elim (fun h => ⟨u₁,Or.inl rfl,h⟩) (fun h => ⟨t₁,Or.inr rfl,h⟩)
  obtain ⟨e₂,he₂,h2⟩ : ∃ e₂,(e₂ = u₂ ∨ e₂ = t₂) ∧ ctx.qH e₂ g ≤ sel.qav :=
    (sel.qbk u₂ t₂ g hg).elim (fun h => ⟨u₂,Or.inl rfl,h⟩) (fun h => ⟨t₂,Or.inr rfl,h⟩)
  have:=sel.qbE u₁ t₁ u₂ t₂ hnc e₁ e₂ he₁ he₂
  have:=ctx.qJ e₁ a g;have:=ctx.qJ e₁ g e₂
  rw [ctx.qK g e₂] at this;omega
lemma qcb {u₁ t₁ u₂ t₂ g₁ g₂ : G} (hnc : ¬ sel.qaI u₁ t₁ u₂ t₂)
    (hg₁ : g₁ ∈ sel.sup u₁ t₁) (hg₂ : g₂ ∈ sel.sup u₂ t₂) :
    2 * (sel.qad + sel.qa3) < ctx.qH g₁ g₂:=by
  have:=sel.qeS hnc (sel.qbk u₁ t₁ g₁ hg₁) hg₂ (by have:=sel.qc2;omega)
  have:=sel.qc2;omega
lemma qc8 {x : G → Fin n} {u₁ t₁ u₂ t₂ : G}
    (hs₁ : sel.survivor x u₁ t₁) (hs₂ : sel.survivor x u₂ t₂) (hne : u₁ ≠ u₂) :
    Disjoint (sel.sup u₁ t₁) (sel.sup u₂ t₂):=by
  rw [Finset.disjoint_left];intro g h1 h2
  have:=sel.qcb (hs₁.2.2.1 u₂ t₂ hne.symm hs₂.1) h1 h2
  rw [ctx.vf] at this;omega
lemma qb2 {u₁ t₁ u₂ t₂ g : G} (hnc : ¬ sel.qaI u₁ t₁ u₂ t₂)
    (hg : g ∈ ctx.qD u₁ sel.qad ∨ g ∈ ctx.qD t₁ sel.qad) : g ∉ sel.sup u₂ t₂:=by
  intro hg₂;simp only [ctx.qO] at hg
  have:=sel.qeS hnc hg hg₂ (by have:=sel.qc2;omega)
  rw [ctx.vf] at this;have:=sel.qc2;omega
lemma qcZ {x : G → Fin n} {u₁ t₁ u₂ t₂ : G}
    (hs₁ : sel.survivor x u₁ t₁) (hs₂ : sel.survivor x u₂ t₂) (hne : u₁ ≠ u₂) :
    Disjoint (ctx.qD u₁ sel.qav) (ctx.qD u₂ sel.qav):=by
  rw [Finset.disjoint_left];intro g h1 h2;rw [ctx.qO] at h1 h2
  have:=sel.qbE u₁ t₁ u₂ t₂ (hs₁.2.2.1 u₂ t₂ hne.symm hs₂.1) u₁ u₂ (Or.inl rfl) (Or.inl rfl)
  have:=ctx.qJ u₁ g u₂;rw [ctx.qK g u₂] at this;have:=sel.qc2;omega
private lemma qbA {u t w g₀ g : G}
    (hg₀w : g₀ ∈ ctx.qD w sel.qa3) (hg₀s : g₀ ∈ sel.sup u t)
    (hgw : g ∈ ctx.qD w sel.qa3) :
    g ∈ ctx.qD u sel.qad ∨ g ∈ ctx.qD t sel.qad:=by
  rw [ctx.qO,ctx.qK w g₀] at hg₀w;rw [ctx.qO] at hgw;have:=sel.qc3
  rcases sel.qbk u t g₀ hg₀s with hb | hb
  · exact Or.inl (by rw [ctx.qO];have:=ctx.qJ u g₀ w
                     have:=ctx.qJ u w g;omega)
  · exact Or.inr (by rw [ctx.qO];have:=ctx.qJ t g₀ w
                     have:=ctx.qJ t w g;omega)
noncomputable def apply (x : G → Fin n) (g : G) : Fin n:=by
  classical
  exact if h : ∃ u t,sel.survivor x u t ∧ g ∈ sel.sup u t then
    sel.τ x h.choose h.choose_spec.choose g
  else x g
lemma ve {x : G → Fin n} {u t g : G}
    (hs : sel.survivor x u t) (hg : g ∈ sel.sup u t) : sel.apply x g = sel.τ x u t g:=by
  classical
  have hex : ∃ u' t',sel.survivor x u' t' ∧ g ∈ sel.sup u' t':=⟨u,t,hs,hg⟩
  simp only [apply,hex,↓reduceDIte]
  have hu' : hex.choose = u:=by
    by_contra hne
    exact Finset.disjoint_left.1 (sel.qc8 hex.choose_spec.choose_spec.1 hs hne)
      hex.choose_spec.choose_spec.2 hg
  have ht' : hex.choose_spec.choose = t :=
    sel.qaB x u _ _ (hu' ▸ hex.choose_spec.choose_spec.1.1) hs.1
  have hcongr : ∀ a b,a = u → b = t → sel.τ x a b g = sel.τ x u t g:=by rintro _ _ rfl rfl;rfl
  exact hcongr _ _ hu' ht'
lemma vc {x : G → Fin n} {g : G}
    (h : ∀ u t,sel.survivor x u t → g ∉ sel.sup u t) : sel.apply x g = x g:=by
  classical
  simp [apply,show ¬ ∃ u t,sel.survivor x u t ∧ g ∈ sel.sup u t from
    fun ⟨u,t,hs,hg⟩ => h u t hs hg]
private lemma auo {x : G → Fin n} {u t g : G}
    (hs : sel.survivor x u t) (hgs : g ∉ sel.sup u t)
    (qc2 : ∀ u' t',u' ≠ u → sel.survivor x u' t' → g ∉ sel.sup u' t') :
    sel.apply x g = x g:=by
  classical
  exact sel.vc fun u' t' hs' hg' =>
    if heq : u' = u then by subst heq;exact hgs (sel.qaB x u' t' t hs'.1 hs.1 ▸ hg')
    else qc2 u' t' heq hs' hg'
private lemma pτc {x₁ x₂ : G → Fin n} {u t w : G}
    (hp₁ : sel.v5 x₁ u t) (hpat : ∀ h,(h ∈ ctx.qD u sel.qad ∨ h ∈ ctx.qD t sel.qad) → x₁ h = x₂ h)
    (hs₁ : sel.proj (sel.τ x₁ u t) w = sel.proj x₁ w) :
    sel.proj (sel.τ x₂ u t) w = sel.proj x₂ w:=by
  by_cases hnear : ∃ g₀ ∈ ctx.qD w sel.qa3,g₀ ∈ sel.sup u t
  · obtain ⟨g₀,hg₀w,hg₀s⟩:=hnear
    have hτ:=sel.qaw (sel.τ x₁ u t) (sel.τ x₂ u t) w fun h hh => by
      by_cases hs : h ∈ sel.sup u t
      · exact sel.τ_local x₁ x₂ u t h hp₁ hpat hs
      · rw [sel.τ_outside x₁ u t h hs,sel.τ_outside x₂ u t h hs]
        exact hpat h (sel.qbA hg₀w hg₀s hh)
    rw [← hτ,hs₁]
    exact sel.qaw x₁ x₂ w fun h hh => hpat h (sel.qbA hg₀w hg₀s hh)
  · exact sel.qaw _ _ w fun h hh => sel.τ_outside x₂ u t h fun hs => hnear ⟨h,hh,hs⟩
lemma qc1 (x : G → Fin n) (w : G) : sel.proj (sel.apply x) w = sel.proj x w:=by
  by_cases hex : ∃ u t,sel.survivor x u t ∧ ∃ g ∈ ctx.qD w sel.qa3,g ∈ sel.sup u t
  · obtain ⟨u,t,hs,g₀,hg₀w,hg₀s⟩:=hex
    rw [← hs.2.2.2 w]
    refine sel.qaw _ _ w fun g hg => ?_
    by_cases hgs : g ∈ sel.sup u t
    · exact sel.ve hs hgs
    · rw [sel.τ_outside x u t g hgs]
      exact sel.auo hs hgs fun u' t' heq hs' hg' => by
        have:=sel.qcb (hs.2.2.1 u' t' heq hs'.1) hg₀s hg'
        rw [ctx.qO] at hg₀w hg;have:=ctx.qJ g₀ w g
        rw [ctx.qK g₀ w] at this;omega
  · exact sel.qaw _ _ w fun g hg =>
      sel.vc fun u t hs hgs => hex ⟨u,t,hs,g,hg,hgs⟩
lemma qaQ {x : G → Fin n} {u t : G} (hs : sel.survivor x u t) :
    ∀ g,(g ∈ ctx.qD u sel.qad ∨ g ∈ ctx.qD t sel.qad) →
      sel.apply x g = sel.τ x u t g:=fun g hg => by
  by_cases hgs : g ∈ sel.sup u t
  · exact sel.ve hs hgs
  · rw [sel.τ_outside x u t g hgs]
    exact sel.auo hs hgs fun u' t' heq hs' =>
      sel.qb2 (hs.2.2.1 u' t' heq hs'.1) hg
lemma qbM {x : G → Fin n} {u t : G} :
    sel.survivor (sel.apply x) u t ↔ sel.survivor x u t:=by
  have hp:=sel.qa4 _ _ (sel.qc1 x)
  constructor
  · intro hs'
    have hpass:=(hp u t).1 hs'.1
    have hnc : ∀ u' t',u' ≠ u → sel.v5 x u' t' → ¬ sel.qaI u t u' t' :=
      fun u' t' hne hp' => hs'.2.2.1 u' t' hne ((hp u' t').2 hp')
    by_cases hex : ∃ t₀,sel.survivor x u t₀
    · obtain ⟨t₀,hs₀⟩:=hex;exact sel.qaB x u t₀ t hs₀.1 hpass ▸ hs₀
    · have hag : ∀ g,(g ∈ ctx.qD u sel.qad ∨ g ∈ ctx.qD t sel.qad) →
          sel.apply x g = x g:=fun g hg => sel.vc fun u₀ t₀ hs₀ =>
        sel.qb2 (hnc u₀ t₀ (fun h => hex ⟨t₀,h ▸ hs₀⟩) hs₀.1) hg
      exact ⟨hpass,(sel.qb3 _ _ u t hag).1 hs'.2.1,hnc,fun w =>
        sel.pτc hs'.1 hag (hs'.2.2.2 w)⟩
  · intro hs
    refine ⟨(hp u t).2 hs.1,
      (sel.qb3 _ _ u t (sel.qaQ hs)).2 (sel.τ_pat_inv x u t hs.1 hs.2.1),
      fun u' t' hne hp' => hs.2.2.1 u' t' hne ((hp u' t').1 hp'),fun w => ?_⟩
    rw [sel.qc1 x w]
    by_cases hex : ∃ g₀ ∈ ctx.qD w sel.qa3,g₀ ∈ sel.sup u t
    · obtain ⟨g₀,hg₀w,hg₀s⟩:=hex
      refine sel.qaw _ _ w fun g hg => ?_
      by_cases hgs : g ∈ sel.sup u t
      · rw [sel.τ_local _ _ u t g ((hp u t).2 hs.1) (sel.qaQ hs) hgs]
        exact sel.τ_involutive x u t hs.1 hs.2.1 g hgs
      · rw [sel.τ_outside _ u t g hgs]
        exact sel.auo hs hgs fun u' t' heq hs' hg' => by
          have:=sel.qcb (hs.2.2.1 u' t' heq hs'.1) hg₀s hg'
          rw [ctx.qO] at hg₀w hg;have:=ctx.qJ g₀ w g
          rw [ctx.qK g₀ w] at this;omega
    · rw [← sel.qc1 x w]
      exact sel.qaw _ _ w fun g hg => sel.τ_outside _ u t g fun h => hex ⟨g,hg,h⟩
lemma qb8 (x : G → Fin n) : sel.apply (sel.apply x) = x:=by
  funext g
  by_cases hex : ∃ u t,sel.survivor x u t ∧ g ∈ sel.sup u t
  · obtain ⟨u,t,hs,hg⟩:=hex
    have hs':=sel.qbM.2 hs
    rw [sel.ve hs' hg,sel.τ_local _ _ u t g hs'.1 (sel.qaQ hs) hg]
    exact sel.τ_involutive x u t hs.1 hs.2.1 g hg
  · have hno : ∀ u t,sel.survivor x u t → g ∉ sel.sup u t:=fun u t hs hg => hex ⟨u,t,hs,hg⟩
    rw [sel.vc fun u t hs => hno u t (sel.qbM.1 hs),
      sel.vc hno]
lemma qcr (g : G) (x : G → Fin n) (u t : G) :
    sel.survivor (shift g x) (g * u) (g * t) ↔ sel.survivor x u t:=by
  constructor
  · rintro ⟨hp,hpat,hnc,hproj⟩
    refine ⟨(sel.qaM g x u t).1 hp,(sel.qcD g x u t).1 hpat,
      fun u' t' hne hp' hc =>
        hnc (g * u') (g * t') (fun h => hne (mul_left_cancel h))
          ((sel.qaM g x u' t').2 hp') ((sel.qa9 g u t u' t').2 hc),
      fun w => by have:=hproj (g * w);rwa [sel.τ_shift,sel.qbm,sel.qbm] at this⟩
  · rintro ⟨hp,hpat,hnc,hproj⟩
    refine ⟨(sel.qaM g x u t).2 hp,(sel.qcD g x u t).2 hpat,
      fun u' t' hne hp' hc => ?_,fun w => ?_⟩
    · have e1 : g * (g⁻¹ * u') = u':=by group
      have e2 : g * (g⁻¹ * t') = t':=by group
      rw [← e1,← e2] at hp' hc
      exact hnc _ _ (fun h => hne (by rw [← e1,h]))
        ((sel.qaM g x _ _).1 hp') ((sel.qa9 g u t _ _).1 hc)
    · rw [← (show g * (g⁻¹ * w) = w by group),sel.τ_shift,sel.qbm,sel.qbm]
      exact hproj (g⁻¹ * w)
lemma qdz (g : G) (x : G → Fin n) : sel.apply (shift g x) = shift g (sel.apply x):=by
  funext h
  by_cases hex : ∃ u t,sel.survivor x u t ∧ g⁻¹ * h ∈ sel.sup u t
  · obtain ⟨u,t,hs,hg⟩:=hex
    rw [sel.ve ((sel.qcr g x u t).2 hs)
        (by simpa [mul_assoc] using (sel.qcA g u t (g⁻¹ * h)).2 hg),sel.τ_shift]
    change sel.τ x u t (g⁻¹ * h) = sel.apply x (g⁻¹ * h)
    exact (sel.ve hs hg).symm
  · rw [sel.vc fun u t hs hg => hex ⟨g⁻¹ * u,g⁻¹ * t,
        (sel.qcr g x _ _).1 (by simpa [mul_assoc] using hs),
        (sel.qcA g _ _ _).1 (by simpa [mul_assoc] using hg)⟩]
    change x (g⁻¹ * h) = sel.apply x (g⁻¹ * h)
    exact (sel.vc fun u t hs hg => hex ⟨u,t,hs,hg⟩).symm
lemma qdZ : sel.apply (qS hn) = qS hn :=
  funext fun _ => sel.vc fun u t hs => absurd hs.1 (sel.qcv u t)
def rad : ℕ :=
  sel.qbt + sel.qav + sel.qbF + max sel.qcE (sel.qad + sel.qbt)
lemma qbw : Qh ctx sel.apply sel.rad:=by
  intro x y g hxy
  have hpatb : ∀ {x₁ x₂ : G → Fin n} (u t : G),g ∈ sel.sup u t → ctx.qH u t ≤ sel.qbt →
      (∀ h ∈ ctx.qD g sel.rad,x₁ h = x₂ h) →
      ∀ h,(h ∈ ctx.qD u sel.qad ∨ h ∈ ctx.qD t sel.qad) → x₁ h = x₂ h :=
    fun u t hg hdt h12 h hh => by
      have hgu : ctx.qH g u ≤ sel.qbt + sel.qav :=
        (sel.qbk u t g hg).elim (fun h1 => by rw [ctx.qK];omega)
          (fun h1 => by rw [ctx.qK] at h1 hdt;exact qe1 h1 hdt (by omega))
      exact h12 h (by
        rcases hh with h1 | h1
        · exact qdv hgu h1 (by unfold rad;omega)
        · exact qdv (qe1 hgu hdt le_rfl) h1 (by unfold rad;omega))
  have hsa : ∀ x₁ x₂ u t,(∀ h ∈ ctx.qD g sel.rad,x₁ h = x₂ h) →
      g ∈ sel.sup u t → sel.survivor x₁ u t → sel.survivor x₂ u t:=fun x₁ x₂ u t h12 hg hs₁ => by
    have hdt:=sel.qbX x₁ u t hs₁.1
    have hgu : ctx.qH g u ≤ sel.qbt + sel.qav :=
      (sel.qbk u t g hg).elim (fun h1 => by rw [ctx.qK];omega)
        (fun h1 => by rw [ctx.qK] at h1 hdt;exact qe1 h1 hdt (by omega))
    have hp:=hpatb u t hg hdt h12
    have hp₂:=(sel.qbD x₁ x₂ u t fun h hh => h12 h (qdv hgu hh (by unfold rad;omega))).1 hs₁.1
    refine ⟨hp₂,(sel.qb3 x₁ x₂ u t hp).1 hs₁.2.1,fun u' t' hne hp' hc => ?_,
      fun w => sel.pτc hs₁.1 hp (hs₁.2.2.2 w)⟩
    have hdu':=sel.qbR x₂ u t u' t' hp₂ hp' hc
    exact hs₁.2.2.1 u' t' hne ((sel.qbD x₁ x₂ u' t' fun h hh =>
      h12 h (qdv (qe1 hgu hdu' le_rfl) hh (by unfold rad;omega))).2 hp') hc
  by_cases hex : ∃ u t,sel.survivor x u t ∧ g ∈ sel.sup u t
  · obtain ⟨u,t,hsx,hg⟩:=hex
    rw [sel.ve hsx hg,sel.ve (hsa x y u t hxy hg hsx) hg]
    exact sel.τ_local x y u t g hsx.1 (hpatb u t hg (sel.qbX x u t hsx.1) hxy) hg
  · rw [sel.vc fun u t hs hg => hex ⟨u,t,hs,hg⟩,
      sel.vc fun u t hs hg =>
        hex ⟨u,t,hsa y x u t (fun h hh => (hxy h hh).symm) hg hs,hg⟩]
    exact hxy g (ctx.vr g _)
lemma qbv : Qe hn sel.apply:=by
  classical
  intro x hx
  have hfin : {u : G | ∃ t,sel.survivor x u t}.Finite :=
    qa0 hx (fun _ ⟨_,hs₁⟩ _ ⟨_,hs₂⟩ => sel.qcZ hs₁ hs₂)
      (fun _ ⟨t,hs⟩ => sel.qcw x _ t hs.1)
  let U:=hfin.toFinset
  have hU : ∀ u,u ∈ U ↔ ∃ t,sel.survivor x u t:=fun _ => hfin.mem_toFinset
  let tgt : G → G:=fun u => if h : ∃ t,sel.survivor x u t then h.choose else u
  have htgt : ∀ u ∈ U,sel.survivor x u (tgt u):=fun u hu => by
    have h:=(hU u).1 hu;simp only [tgt,h,↓reduceDIte];exact h.choose_spec
  have hdj : (U : Set G).PairwiseDisjoint (fun u => sel.sup u (tgt u)) :=
    fun u hu v hv => sel.qc8 (htgt u hu) (htgt v hv)
  have hout : ∀ g,g ∉ U.biUnion (fun u => sel.sup u (tgt u)) → sel.apply x g = x g :=
    fun g hg => sel.vc fun u t hs hgs =>
      have hu:=(hU u).2 ⟨t,hs⟩
      hg (mem_biUnion.2 ⟨u,hu,sel.qaB x u t (tgt u) hs.1 (htgt u hu).1 ▸ hgs⟩)
  refine ⟨v1 hx hout,qea hx hout ?_⟩
  rw [qa6 U _ hdj,qa6 U _ hdj]
  exact sum_congr rfl fun u hu => by
    rw [qdI fun g hg => sel.ve (htgt u hu) hg]
    exact sel.τ_live_eq x u (tgt u) (htgt u hu).1 (htgt u hu).2.1
end Q6
section ConcreteLayers
variable {G : Type} [Group G] {ctx : Qa G} {n : ℕ} {hn : 2 ≤ n}
variable (sp : Qn ctx n hn)
noncomputable def vH (c : Fin sp.C) : Q6 G ctx hn where
  α:=Qz G (ctx.b (2 * sp.J) + 1)
  proj:=jm sp c
  v5:=qai sp c
  pat:=fun _ _ _ => True
  qaI:=vE sp
  τ:=fun x u t => vp x t (sp.jp u .upper)
  sup:=fun u t => by classical exact insert t {sp.jp u .upper}
  qa3:=3 * sp.r
  qav:=sp.r / 2
  qbt:=sp.L + sp.R
  qad:=7 * sp.r
  qcE:=sp.J + 3 * sp.r
  qcB:=100 * sp.R
  qbF:=2 * sp.L + 102 * sp.R
  qc2:=by have:=vv sp;omega
  qc3:=by omega
  qaw:=fun _ _ _ => qar sp c _ _ _
  qaB:=fun _ _ _ _ => qaT sp
  qa4:=fun x y h u t => by
    have hk : vF sp c x u = vF sp c y u:=by classical simp only [vF,h]
    simp only [qai,h u,hk]
  qaM:=fun g x u t => by
    have hk : vF sp c (shift g x) (g * u) = vF sp c x u:=by
      rw [qbr,qbr];exact qdQ ctx _ _ (qbQ sp c) sp.J g x u
    simp only [qai,qbQ,qdp,ctx.vm,hk]
    exact ⟨fun ⟨a,b,d,i,hd,ht,hgt,hks⟩ => ⟨a,b,d,i,hd,mul_left_cancel ht,hgt,hks⟩,
      fun ⟨a,b,d,i,hd,ht,hgt,hks⟩ => ⟨a,b,d,i,hd,congrArg (g * ·) ht,hgt,hks⟩⟩
  qcv:=fun u _ ⟨_,hp,_⟩ => by
    classical simp [jm,sp.qbJ u c] at hp
  qbD:=fun x y u _ hxy => by
    have hp:=qar sp c x y u fun g hg => hxy g (ctx.jl u (by omega) hg)
    have hk : vF sp c x u = vF sp c y u:=by
      rw [qbr,qbr]
      exact qdR ctx (jm sp c) (·.key) (qar sp c) hxy
    simp only [qai,hp,hk]
  qbX:=fun _ u _ ⟨_,_,δ,_,hδ,ht,_,_⟩ => ht ▸ vY sp c u δ hδ
  qcw:=fun x u _ ⟨_,hp,_⟩ => by
    classical simp only [jm] at hp;split_ifs at hp with hst;exact qap sp hst.1
  qcD:=fun _ _ _ _ => Iff.rfl
  qb3:=fun _ _ _ _ _ => Iff.rfl
  qa9:=fun _ _ _ _ _ => by simp [vE,ctx.vm]
  qbR:=fun _ _ _ _ _ hp₁ hp₂ hc => by
    obtain ⟨_,_,δ₁,_,hδ₁,ht₁,_,_⟩:=hp₁;obtain ⟨_,_,δ₂,_,hδ₂,ht₂,_,_⟩:=hp₂
    have h:=qdy (ht₁ ▸ vY sp c _ δ₁ hδ₁)
      (ht₂ ▸ vY sp c _ δ₂ hδ₂) hc
    omega
  qbE:=fun _ _ _ _ hnc _ _ ha hb => by
    simp only [vE,not_or,not_le] at hnc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> tauto
  qcA:=fun g u t h => by
    classical simp only [mem_insert,mem_singleton,sp.qbz]
    exact ⟨fun hh => hh.imp mul_left_cancel mul_left_cancel,
      fun hh => hh.imp (congrArg (g * ·)) (congrArg (g * ·))⟩
  qbk:=fun u t g hg => by
    classical simp only [mem_insert,mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact Or.inr (by simp [ctx.vf])
    · exact Or.inl (sp.vo u .upper)
  qbm:=qbQ sp c
  τ_outside:=fun x u t g hg => by
    classical simp only [mem_insert,mem_singleton,not_or] at hg
    exact jz x hg.1 hg.2
  τ_shift:=fun g x u t => by rw [qd3,sp.qbz]
  τ_local:=fun x y u t g _ hxy hg => by
    classical
    have ht:=hxy t (Or.inr (ctx.vr t _))
    have hc:=hxy _ (Or.inl (show sp.jp u .upper ∈ ctx.qD u (7 * sp.r) by
      rw [ctx.qO];have:=sp.vo u .upper;omega))
    simp only [mem_insert,mem_singleton] at hg
    rcases hg with rfl | rfl
    · rw [jA,jA,hc]
    · rw [jy,jy,ht]
  τ_pat_inv:=fun _ _ _ _ _ => trivial
  τ_involutive:=fun x u t _ _ g _ => congrFun (qbL x t (sp.jp u .upper)) g
  τ_live_eq:=fun x u t _ _ => by
    classical
    set s:=sp.jp u .upper
    let S : Finset G:=insert t {s}
    have hgo : ∀ z : G → Fin n,∀ g ∈ S,
        z g ≠ ⟨0,by omega⟩ → vp z t s (Equiv.swap t s g) ≠ ⟨0,by omega⟩:=fun z g hg hz => by
      rcases (by simpa [S] using hg : g = t ∨ g = s) with rfl | rfl
      · simpa [Equiv.swap_apply_left,jy] using hz
      · simpa [Equiv.swap_apply_right,jA] using hz
    have hmem : ∀ g ∈ S,Equiv.swap t s g ∈ S:=fun g hg => by
      rcases (by simpa [S] using hg : g = t ∨ g = s) with rfl | rfl <;> simp [S]
    exact card_bij (fun g _ => Equiv.swap t s g)
      (fun g hg => by
        simp only [mem_filter,decide_eq_true_eq] at hg ⊢
        exact ⟨hmem g hg.1,by have:=hgo (vp x t s) g hg.1 hg.2;rwa [qbL] at this⟩)
      (fun _ _ _ _ h => (Equiv.swap t s).injective h)
      (fun g hg => ⟨Equiv.swap t s g,by
        simp only [mem_filter,decide_eq_true_eq] at hg ⊢;exact ⟨hmem g hg.1,hgo x g hg.1 hg.2⟩,
        (Equiv.swap t s).apply_symm_apply g⟩)
private lemma qbO {x y : G → Fin n} {v : G}
    (hxy : ∀ g ∈ ctx.qD v (20 * sp.R),x g = y g) :
    jo sp x v = jo sp y v:=by
  classical
  simp only [jo,sp.jJ x y v hxy,
    sp.jL x y v fun g hg => hxy g (ctx.jl v (by omega) hg)]
private lemma qcT {x y : G → Fin n} {v w : G}
    (hxy : ∀ g,(g ∈ ctx.qD v (20 * sp.R) ∨ g ∈ ctx.qD w (20 * sp.R)) → x g = y g) :
    (qU sp x v w ↔ qU sp y v w) ∧
    (qZ sp x v w ↔ qZ sp y v w):=by
  have hv:=fun g hg => hxy g (Or.inl hg)
  have hw:=fun g hg => hxy g (Or.inr hg)
  have hdv:=sp.jL x y v fun g hg => hv g (ctx.jl v (by omega) hg)
  have hdw:=sp.jL x y w fun g hg => hw g (ctx.jl w (by omega) hg)
  constructor
  · simp only [qU,sp.jJ x y v hv,hdv]
    exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,fun g hg => (hw g hg).symm.trans (e g hg)⟩,
      fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,fun g hg => (hw g hg).trans (e g hg)⟩⟩
  · simp only [qZ,sp.jJ x y v hv,hdv,
      sp.jJ x y w hw,hdw]
    exact ⟨fun ⟨a,b,c,d,e,f,i,j,k,l,m⟩ =>
        ⟨a,b,c,d,e,f,i,j,k,l,fun g hg ho => (hw g hg).symm.trans (m g hg ho)⟩,
      fun ⟨a,b,c,d,e,f,i,j,k,l,m⟩ =>
        ⟨a,b,c,d,e,f,i,j,k,l,fun g hg ho => (hw g hg).trans (m g hg ho)⟩⟩
private lemma qde [DecidableEq G] {x : G → Fin n} {v w g : G}
    (hg : g ∉ ctx.qD v sp.R ∪ ctx.qD w sp.R) : qQ sp x v w g = x g:=by
  simp only [mem_union,not_or] at hg;simp only [qQ]
  split_ifs
  · rw [sp.jP _ _ _ _ hg.2,sp.jt _ _ _ _ hg.1]
  · rw [sp.jU _ _ _ hg.2,sp.jt _ _ _ _ hg.1]
  · rfl
private lemma qb0 (g : G) (x : G → Fin n) (v w : G) :
    (qU sp (shift g x) (g * v) (g * w) ↔ qU sp x v w) ∧
    (qZ sp (shift g x) (g * v) (g * w) ↔ qZ sp x v w):=by
  have hi₁ : (g * v)⁻¹ * (g * w) = v⁻¹ * w:=by group
  have hi₂ : (g * w)⁻¹ * (g * v) = w⁻¹ * v:=by group
  constructor
  · simp only [qU,sp.vA,sp.vB]
    exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,fun u hu => by
        simpa [shift] using e (g * u) ((ctx.jZ g w u _).2 hu)⟩,
      fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,fun u hu => by
        simpa [shift] using e (g⁻¹ * u) ((ctx.jZ g w (g⁻¹ * u) _).1 (by simpa [mul_assoc] using hu))⟩⟩
  · simp only [qZ,sp.vA,sp.vB,hi₁,hi₂]
    exact ⟨fun ⟨a,b,c,d,e,f,i,j,k,l,m⟩ =>
        ⟨a,b,c,d,e,f,i,j,k,l,fun u hu ho => by
          simpa [shift] using m (g * u) ((ctx.jZ g w u _).2 hu)
            fun h => ho ((ctx.jZ g w u _).1 h)⟩,
      fun ⟨a,b,c,d,e,f,i,j,k,l,m⟩ =>
        ⟨a,b,c,d,e,f,i,j,k,l,fun u hu ho => by
          simpa [shift] using m (g⁻¹ * u)
            ((ctx.jZ g w (g⁻¹ * u) _).1 (by simpa [mul_assoc] using hu))
            fun h => ho (by simpa [mul_assoc] using (ctx.jZ g w (g⁻¹ * u) _).2 h)⟩⟩
private lemma qdF (g : G) (x : G → Fin n) (v w : G) :
    qQ sp (shift g x) (g * v) (g * w) = shift g (qQ sp x v w):=by
  classical
  have ⟨he,hc⟩:=qb0 sp g x v w
  simp only [qQ,he,hc,sp.vB,
    show (g * v)⁻¹ * (g * w) = v⁻¹ * w by group,
    show (g * w)⁻¹ * (g * v) = w⁻¹ * v by group,
    sp.qbi,sp.qbf,sp.qbh]
  split_ifs <;> rfl
private lemma qfb [DecidableEq G] {x y : G → Fin n} {v w g : G}
    (hxy : ∀ h,(h ∈ ctx.qD v (41 * sp.R) ∨ h ∈ ctx.qD w (41 * sp.R)) → x h = y h)
    (hd : sp.D / 2 ≤ ctx.qH v w ∧ ctx.qH v w ≤ sp.D)
    (hg : g ∈ ctx.qD v sp.R ∪ ctx.qD w sp.R) :
    qQ sp x v w g = qQ sp y v w g:=by
  classical
  have h20 : ∀ h,(h ∈ ctx.qD v (20 * sp.R) ∨ h ∈ ctx.qD w (20 * sp.R)) → x h = y h :=
    fun h hh => hxy h (hh.elim (fun h' => Or.inl (ctx.jl v (by omega) h'))
      (fun h' => Or.inr (ctx.jl w (by omega) h')))
  have ⟨he_i,hc_i⟩:=qcT sp h20
  have hdv:=sp.jL x y v fun h hh => h20 h (Or.inl (ctx.jl v (by omega) hh))
  have hR20 : sp.R ≤ 20 * sp.R:=by omega
  simp only [qQ,he_i,hc_i]
  split_ifs with he hc
  · have hex:=he_i.2 he;simp only [hdv]
    rcases mem_union.1 hg with hgv | hgw
    · rw [sp.jP _ _ _ _ (qbb sp hd.1 (ctx.jl v hR20 hgv)),
        sp.jP _ _ _ _ (qbb sp hd.1 (ctx.jl v hR20 hgv))]
      exact qbK sp hex.1 he.1
        ((sp.jn y v he.1).jR (by rwa [ctx.jT])) g hgv
    · exact qep sp
        (fun u hu => by rw [sp.jt _ _ _ _ (qcJ sp hd.1 hu)];exact hex.2.2.2.2 u hu)
        (fun u hu => by rw [sp.jt _ _ _ _ (qcJ sp hd.1 hu)];exact he.2.2.2.2 u hu)
        (by rw [ctx.jT,ctx.qK];exact hd.1)
        (by rw [ctx.jT,ctx.qK];exact hd.2) g hgw
  · simp only [hdv]
    rcases mem_union.1 hg with hgv | hgw
    · rw [sp.jU _ _ _ (qbb sp hd.1 (ctx.jl v hR20 hgv)),
        sp.jU _ _ _ (qbb sp hd.1 (ctx.jl v hR20 hgv))]
      exact qbK sp (hc_i.2 hc).1 hc.1 (sp.jn y v hc.1).jI g hgv
    · rw [sp.jX _ _ _ hgw,sp.jX _ _ _ hgw]
  · exact h20 g ((mem_union.1 hg).elim (fun h' => Or.inl (ctx.jl v hR20 h'))
      (fun h' => Or.inr (ctx.jl w hR20 h')))
private lemma qev [DecidableEq G] {x : G → Fin n} {v w : G}
    (hd : sp.D / 2 ≤ ctx.qH v w ∧ ctx.qH v w ≤ sp.D)
    (hp : qU sp x v w ∨ qZ sp x v w) :
    (qU sp (qQ sp x v w) v w ∨ qZ sp (qQ sp x v w) v w) ∧
    (∀ g ∈ ctx.qD v sp.R ∪ ctx.qD w sp.R,qQ sp (qQ sp x v w) v w g = x g) ∧
    vR hn (ctx.qD v sp.R ∪ ctx.qD w sp.R) (qQ sp x v w) =
      vR hn (ctx.qD v sp.R ∪ ctx.qD w sp.R) x:=by
  classical
  let B:=ctx.qD
  let R:=sp.R
  have hpr : sp.D / 2 ≤ ctx.qH 1 (w⁻¹ * v) ∧ ctx.qH 1 (w⁻¹ * v) ≤ sp.D:=by
    rw [ctx.jT,ctx.qK];exact hd
  have hdv : Disjoint (B v R) (B w R) :=
    Finset.disjoint_left.2 fun _ hv hw => qbb sp hd.1 (ctx.jl v (by omega) hv) hw
  have hsp : ∀ z,vR hn (B v R ∪ B w R) z = vR hn (B v R) z + vR hn (B w R) z:=fun z => by
    simp only [vR,filter_union]
    exact card_union_of_disjoint (hdv.mono (filter_subset _ _) (filter_subset _ _))
  have hl0 : ∀ z,(∀ u ∈ B w R,z u = ⟨0,by omega⟩) → vR hn (B w R) z = 0:=fun z hz => by
    simp [vR,filter_eq_empty_iff];exact hz
  have hlM : ∀ z,sp.qA z w →
      (sp.qB z w).upper = jB G (ctx.b (2 * sp.J) + 1) n hn sp.C →
      (sp.qB z w).lower = jB G (ctx.b (2 * sp.J) + 1) n hn sp.C →
      vR hn (B w R) z = sp.M:=fun z hz hu hl => by
    rw [qd9 sp hz,hu,hl];simp [qem]
  have hR20 : R ≤ 20 * R:=by omega
  have hsv : ∀ {bd : Qd G (ctx.b (2 * sp.J) + 1) n hn sp.C} {y : G → Fin n},
      sp.qA x v → bd.Valid ctx sp.D sp.L →
      (∀ u ∈ B v (20 * R),y u = sp.qT x v bd u) →
      sp.qA y v ∧ sp.qB y v = bd:=fun hfv hbv hy =>
    ⟨(sp.jJ _ _ v hy).2 (sp.jC x v _ hfv hbv),
      (sp.jL _ _ v fun u hu => hy u (ctx.jl v hR20 hu)).trans
        (sp.jD x v _ hfv hbv)⟩
  have hrv : ∀ {y : G → Fin n} {bd : Qd G (ctx.b (2 * sp.J) + 1) n hn sp.C} (g : G),
      sp.qA y v → sp.qA x v → bd = sp.qB x v → g ∈ B v R →
      sp.qT y v bd g = x g:=fun g hfy hfx hbd hgv => by
    subst hbd;exact qeq sp
      (sp.jC _ v _ hfy (sp.jn x v hfx)) hfx
      (sp.jD _ v _ hfy (sp.jn x v hfx)) g hgv
  rcases hp with he | hc
  · set bd:=(sp.qB x v).jR (v⁻¹ * w)
    set x₁:=sp.qT x v bd;set y:=sp.qX x₁ w (w⁻¹ * v)
    have hm : qQ sp x v w = y:=by simp [qQ,he,bd,x₁,y]
    have hbv : bd.Valid ctx sp.D sp.L:=(sp.jn x v he.1).jR (by rw [ctx.jT];exact hd)
    have he₁ : ∀ u ∈ B w (20 * R),x₁ u = ⟨0,by omega⟩:=fun u hu => by
      change sp.qT x v bd u = _
      rw [sp.jt _ _ _ _ (qcJ sp hd.1 hu)];exact he.2.2.2.2 u hu
    have ⟨hfw,hdw⟩:=sp.jQ x₁ w (w⁻¹ * v) he₁ hpr.1 hpr.2
    have ⟨hfy,hdy⟩:=hsv (y:=y) he.1 hbv fun u hu => sp.jP x₁ w (w⁻¹ * v) u (qbb sp hd.1 hu)
    have hc' : qZ sp y v w :=
      ⟨hfy,by rw [hdy];rfl,by rw [hdy];rfl,by rw [hdy];rfl,
        hfw,by rw [hdw];rfl,by rw [hdw];rfl,by rw [hdw];rfl,by rw [hdw];rfl,by rw [hdw];rfl,
        fun u hu ho => by change sp.qX x₁ w _ u = _;rw [sp.jP _ _ _ _ ho];exact he₁ u hu⟩
    have hne : ¬ qU sp y v w:=fun h => jV sp h hc'
    rw [hm];refine ⟨Or.inr hc',fun g hg => ?_,?_⟩
    · simp only [qQ,hne,hc',↓reduceIte]
      rcases mem_union.1 hg with hgv | hgw
      · rw [sp.jU _ _ _ (qbb sp hd.1 (ctx.jl v hR20 hgv))]
        exact hrv g hfy he.1 (by rw [hdy];exact qe9 sp _ _ he.2.1 he.2.2.1 he.2.2.2.1) hgv
      · rw [sp.jX _ _ _ hgw];exact (he.2.2.2.2 g (ctx.jl w hR20 hgw)).symm
    · rw [hsp,hsp,qd9 sp hfy,qd9 sp he.1,hdy,
        hl0 x fun u hu => he.2.2.2.2 u (ctx.jl w hR20 hu),
        hlM y hfw (by rw [hdw];rfl) (by rw [hdw];rfl)]
      have hrw:=qct sp sp.M (sp.qB x v).upper false (by simpa using he.2.2.2.1)
      simp only [Bool.false_eq_true,↓reduceIte,add_zero] at hrw
      dsimp only [bd,Qd.jR,rWt] at hrw ⊢;omega
  · set bd:=(sp.qB x v).jI
    set x₁:=sp.qT x v bd;set y:=sp.jG x₁ w
    have hne : ¬ qU sp x v w:=fun h => jV sp h hc
    have hm : qQ sp x v w = y:=by simp [qQ,hne,hc,bd,x₁,y]
    have hbv:=(sp.jn x v hc.1).jI
    have ⟨hfy,hdy⟩:=hsv hc.1 hbv fun u hu => sp.jU x₁ w u (qbb sp hd.1 hu)
    have hyw : ∀ u ∈ B w (20 * R),y u = ⟨0,by omega⟩:=fun u hu => by
      by_cases hR : u ∈ B w R
      · exact sp.jX x₁ w u hR
      · change sp.jG x₁ w u = _;rw [sp.jU _ _ _ hR]
        change sp.qT x v bd u = _;rw [sp.jt _ _ _ _ (qcJ sp hd.1 hu)]
        exact hc.2.2.2.2.2.2.2.2.2.2 u hu hR
    have he' : qU sp y v w :=
      ⟨hfy,by rw [hdy];rfl,by rw [hdy];rfl,by rw [hdy];rfl,hyw⟩
    rw [hm];refine ⟨Or.inl he',fun g hg => ?_,?_⟩
    · simp only [qQ,he',↓reduceIte]
      rcases mem_union.1 hg with hgv | hgw
      · rw [sp.jP _ _ _ _ (qbb sp hd.1 (ctx.jl v hR20 hgv))]
        exact hrv g hfy hc.1 (by rw [hdy];exact qe8 sp _ _ hc.2.1 hc.2.2.1 hc.2.2.2.1) hgv
      · have ⟨hfi,hdi⟩:=sp.jQ
          (sp.qT y v ((sp.qB y v).jR (v⁻¹ * w))) w (w⁻¹ * v)
          (fun u hu => by rw [sp.jt _ _ _ _ (qcJ sp hd.1 hu)];exact hyw u hu) hpr.1 hpr.2
        have hdxw : sp.qB x w = vU G (ctx.b (2 * sp.J) + 1) n hn sp.C (some (w⁻¹ * v)):=by
          have:=hc.2.2.2.2.2;cases h : sp.qB x w;simp_all [vU]
        exact qeq sp hfi hc.2.2.2.2.1 (hdi.trans hdxw.symm) g hgw
    · rw [hsp,hsp,qd9 sp hfy,qd9 sp hc.1,hdy,
        hlM x hc.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.1,
        hl0 y fun u hu => sp.jX x₁ w u hu]
      have hrw:=qct sp sp.M (sp.qB x v).upper true (by simpa using hc.2.2.2.1)
      simp only [↓reduceIte,add_zero] at hrw
      simp only [Qd.jI];dsimp only [rWt] at hrw ⊢;omega
noncomputable def qae : Q6 G ctx hn where
  α:=Vt G (ctx.b (2 * sp.J) + 1)
  proj:=jo sp
  v5:=jN sp
  pat:=fun x v w => qU sp x v w ∨ qZ sp x v w
  qaI:=jF sp
  τ:=qQ sp
  sup:=fun v w => by classical exact ctx.qD v sp.R ∪ ctx.qD w sp.R
  qa3:=20 * sp.R
  qav:=sp.R
  qbt:=sp.D
  qad:=41 * sp.R
  qcE:=sp.J + 20 * sp.R
  qcB:=10 * sp.D
  qbF:=12 * sp.D
  qc2:=by have:=VS sp;omega
  qc3:=by omega
  qaw:=fun _ _ _ => qbO sp
  qaB:=fun _ _ _ _ => vC sp
  qa4:=fun x y h v w => by
    have hk : js sp x v = js sp y v:=by
      rw [qaC,qaC];exact qdK ctx _ _ _ h v
    simp only [jN,h v,hk]
  qaM:=fun g x v w => by
    have hk : js sp (shift g x) (g * v) = js sp x v:=by
      rw [qaC,qaC];exact qdQ ctx _ _ (qbN sp) sp.J g x v
    simp only [jN,qbN,hk]
    exact ⟨fun ⟨a,b,hw,hks⟩ => ⟨a,b,mul_left_cancel (a:=g) (by simpa [mul_assoc] using hw),hks⟩,
      fun ⟨a,b,hw,hks⟩ => ⟨a,b,by rw [hw];group,hks⟩⟩
  qcv:=fun v _ ⟨_,hp,_,_⟩ => by
    rw [jr sp (vd sp v)] at hp;cases hp
  qbD:=fun x y v _ hxy => by
    have hp:=qbO sp fun g hg => hxy g (ctx.jl v (by omega) hg)
    have hk : js sp x v = js sp y v:=by
      rw [qaC,qaC];exact qdR ctx _ _ (fun _ _ _ => qbO sp) hxy
    simp only [jN,hp,hk]
  qbX:=fun _ _ _ h => (vi sp h).2
  qcw:=fun _ _ _ h => qeE sp (vx sp h)
  qcD:=fun g x v w => or_congr (qb0 sp g x v w).1 (qb0 sp g x v w).2
  qb3:=fun _ _ v w hxy =>
    have h:=qcT sp fun g hg => hxy g (hg.elim (fun h' => Or.inl (ctx.jl v (by omega) h'))
      (fun h' => Or.inr (ctx.jl w (by omega) h')))
    or_congr h.1 h.2
  qa9:=fun _ _ _ _ _ => by simp [jF,ctx.vm]
  qbR:=fun _ _ _ _ _ hp₁ hp₂ hc => by
    have h:=qdy (vi sp hp₁).2 (vi sp hp₂).2 hc
    omega
  qbE:=fun _ _ _ _ hnc _ _ ha hb => by
    simp only [jF,not_or,not_le] at hnc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> tauto
  qcA:=fun g v w h => by
    classical simp only [mem_union]
    exact ⟨fun hh => hh.imp (ctx.jZ g v h sp.R).1 (ctx.jZ g w h sp.R).1,
      fun hh => hh.imp (ctx.jZ g v h sp.R).2 (ctx.jZ g w h sp.R).2⟩
  qbk:=fun _ _ _ hg => by
    classical simp only [mem_union,ctx.qO] at hg;exact hg
  qbm:=qbN sp
  τ_outside:=fun _ _ _ _ hg => by classical exact qde sp hg
  τ_shift:=qdF sp
  τ_local:=fun _ _ _ _ _ hp hxy hg => by
    classical exact qfb sp hxy (vi sp hp) hg
  τ_pat_inv:=fun _ _ _ hp hpat => by
    classical exact (qev sp (vi sp hp) hpat).1
  τ_involutive:=fun _ _ _ hp hpat g hg => by
    classical exact (qev sp (vi sp hp) hpat).2.1 g hg
  τ_live_eq:=fun _ _ _ hp hpat => by
    classical exact (qev sp (vi sp hp) hpat).2.2
private noncomputable def qfe : Qg ctx sp :=
  let Sh:=fun b => (ss sp b)^[10 * sp.W]
  let E:=fun c => (vH sp c).apply
  let Pv:=(qae sp).apply
  let rE:=(vH sp ⟨0,sp.hC⟩).rad
  let rS:=10 * sp.W * (2 * sp.D)
  let rP:=(qae sp).rad
  let hSl:=fun b => vX (qeR sp b) (10 * sp.W)
  let hEl:=fun cs => qb7 sp E (rE:=rE) (fun c => (vH sp c).qbw) cs
  { Qf:=E
    S:=Sh true
    QG:=Sh false
    P:=Pv
    F:=fun x => (Sh true ∘ Pv)^[sp.K] (Sh true (qW sp E (List.finRange sp.C) x))
    Qt:=fun x => qW sp E (List.finRange sp.C).reverse (Sh false ((Pv ∘ Sh false)^[sp.K] x))
    qdO:=rE
    qdC:=rS
    qeL:=rP
    qel:=sp.K * (rS + rP) + rS + sp.C * rE
    VZ:=fun _ => rfl
    QZ:=fun _ => rfl
    QS:=fun c => (vH sp c).qb8
    Vm:=qdr sp true (10 * sp.W)
    Vp:=qdr sp false (10 * sp.W)
    Vh:=(qae sp).qb8
    Vy:=fun c => (vH sp c).qbw
    V4:=hSl true
    VO:=hSl false
    V5:=(qae sp).qbw
    VN:=by
      have hEf:=hEl (List.finRange sp.C);rw [List.length_finRange] at hEf
      exact qb6 (vb
        (vX (vb (hSl true) (qae sp).qbw) sp.K)
        (vb (hSl true) hEf)) (by dsimp only [rS,rP,rE];omega)
    Vi:=by
      have hEr:=hEl (List.finRange sp.C).reverse;rw [List.length_reverse,List.length_finRange] at hEr
      exact qb6 (vb hEr
        (vb (hSl false)
          (vX (vb (qae sp).qbw (hSl false)) sp.K)))
        (by dsimp only [rS,rP,rE]
            have : sp.K * ((qae sp).rad + 10 * sp.W * (2 * sp.D)) =
              sp.K * (10 * sp.W * (2 * sp.D) + (qae sp).rad):=by ring
            omega)
    Vx:=fun c => (vH sp c).qdz
    VR:=qcQ sp true (10 * sp.W)
    Vz:=qcQ sp false (10 * sp.W)
    VT:=(qae sp).qdz
    Vk:=fun c => (vH sp c).qdZ
    Q4:=qc9 sp true (10 * sp.W)
    Vr:=qc9 sp false (10 * sp.W)
    Vq:=(qae sp).qdZ
    Qy:=fun c => (vH sp c).qbv
    QO:=jW hn (qbW sp true) _
    QF:=jW hn (qbW sp false) _
    Qr:=(qae sp).qbv
    VE:=fun c x u t hs => by
      classical
      have hs' : (vH sp c).survivor x u t:=by simpa [Q6.survivor,vH,Qv] using hs
      have ht : t ∈ (vH sp c).sup u t:=by simp [vH]
      have hcs : sp.jp u .upper ∈ (vH sp c).sup u t:=by simp [vH]
      exact ⟨by change (vH sp c).apply x t = _;rw [(vH sp c).ve hs' ht];simp [vH,jA],
        by change (vH sp c).apply x _ = _;rw [(vH sp c).ve hs' hcs];simp [vH,jy]⟩
    QK:=fun c x g h => by
      classical
      refine (vH sp c).vc fun u t hs hg => ?_
      simp only [vH,mem_insert,mem_singleton] at hg
      exact hg.elim (h u t (by simpa [Q6.survivor,vH,Qv] using hs)).1
        (h u t (by simpa [Q6.survivor,vH,Qv] using hs)).2
    Vb:=qcs sp true (10 * sp.W)
    QT:=qal sp true (10 * sp.W)
    QV:=fun _ _ => qci sp true (10 * sp.W)
    Ve:=fun _ _ => qcR sp true (10 * sp.W)
    Q2:=qcs sp false (10 * sp.W)
    QL:=qal sp false (10 * sp.W)
    QM:=fun _ _ => qci sp false (10 * sp.W)
    Q7:=fun _ _ => qcR sp false (10 * sp.W)
    VB:=fun _ _ _ _ hc => by simpa [Nat.cast_mul] using qcS sp true (10 * sp.W) hc
    Vl:=fun _ _ _ _ hc => by simpa [Nat.cast_mul] using qcS sp false (10 * sp.W) hc
    Vn:=QH.iterate (qcj sp true) (qaq sp true) (10 * sp.W)
    Vd:=QH.iterate (qcj sp false) (qaq sp false) (10 * sp.W)
    Qq:=fun x v w hs g hg => by
      classical
      exact (qae sp).ve (by simpa [Q6.survivor,qae,Qo] using hs)
        (by simpa [qae] using hg)
    Qu:=fun x g h => by
      classical
      exact (qae sp).vc fun v w hs hg =>
        h v w (by simpa [Q6.survivor,qae,Qo] using hs) (by simpa [qae] using hg) }
end ConcreteLayers
noncomputable def qen {G : Type} [Group G] (ctx : Qa G) {n : ℕ} {hn : 2 ≤ n}
    (code : Qn ctx n hn) : Qg ctx code:=qfe (ctx:=ctx) code
end OMA.MO364509.Qag
namespace OMA.MO364509.Qaf
open Function OMA.S_mo_364509 OMA.MO364509.V9
private abbrev z0 {n:ℕ}(hn:2<=n):Fin n:=⟨0,by omega⟩
private lemma qcI {α:Type*}(f g:α->α)(k:ℕ)(x:α):f ((g∘f)^[k] x)=(f∘g)^[k] (f x):=by induction k generalizing x with|zero=>rfl|succ k h=>rw[iterate_succ_apply,iterate_succ_apply];exact h _
lemma q0 {α:Type*} [DecidableEq α] {m:ℕ} [NeZero m](s:Finset α)(f:α->Option (Fin m)):∑w∈s.filter (fun w=>(f w).isSome),(f w).getD 0=∑w∈s,(f w).getD 0:=Finset.sum_subset (Finset.filter_subset _ _) fun _ c a=>by simp[c]at a;simp[a]
noncomputable abbrev Cd (p:Prop):=Classical.propDecidable p
structure Qc {G:Type} [Group G]{ctx:Qa G}{n:ℕ}{hn:2<=n}{code:Qn ctx n hn}(lay:Qg ctx code) where
 qba:List (Fin code.C)
 qbS:qba.length=code.C
 qdi:qba.Nodup
 Qx:(G->Fin n)->G->Fin n
 V8:∀x,Qx x=qW code lay.Qf qba x
 QA:(G->Fin n)->G->Fin n
 qM:ℤ
 qdo:qM=10*code.W\/qM=-(10*code.W)
 sign:ℤ
 qff:sign=1\/sign=-1
 bus:G->ℤ
 qeG:∀u v,(bus u-bus v).natAbs<=ctx.qH u v
 qec:∀j:ℤ,bus (ctx.z (sign*j))=j
 ray:G->ℕ->G
 qeT:∀v,ray v 0=v
 qeU:∀v k,ctx.qH (ray v k) (ray v (k+1))=1
 qcC:∀v k,bus (ray v k)=bus v+k
 qeK:∀v,∃k₀:ℕ,∃j₀:ℤ,∀k,k₀<=k->ray v k=ctx.z (sign*(j₀+(k-k₀:ℕ)))
 V0:∀x v,((ctx.qD v (10*code.R)).filter fun g=>@decide (Qx x g≠ x g) (Cd _)).card<=code.C
 Vv:∀{x g},Qx x g≠ x g->∃q,x q≠ z0 hn/\ctx.qH g q<=code.L+2*code.R
 E_seed_pre:∀{x w},code.jE (Qx x) w->∃q∈ctx.qD w code.r,x q≠ z0 hn
 E_seed_rig:∀{x v w},code.qA x v->w∈ctx.qD v (5*code.R)->code.jE (Qx x) w->w=v
 QU:∀x v,code.jE (QA x) v↔ code.jE x v
 Vs:∀x v,code.qA (QA x) v↔ code.qA x v
 Vo:∀x g,(∀v,code.qA x v->g∉ctx.qD v code.R)->QA x g=x g
 Vf:∀x v,code.qA x v->(code.qB (QA x) v).isHead=(code.qB x v).isHead/\(code.qB (QA x) v).jM=(code.qB x v).jM/\(code.qB (QA x) v).jH=(code.qB x v).jH
 Qaa:∀x ch p m,qaD code x ch p->qI code (QA x) ch p m=qI code x ch p (m+qM)
 Qae:QH code QA
 Q4:QA (qS hn)=qS hn
 VF:Qe hn QA
 Qac:Qh ctx QA lay.qdC
section Core
open scoped Classical
variable {G:Type} [Group G]{n:ℕ}{hn:2<=n}
section M1
variable {O:Qa G}{Q:Qn O n hn}
def qc4 (Y:Qg O Q):Qc Y:=⟨_,List.length_finRange,List.nodup_finRange _,Y.E,fun _=>rfl,Y.S,10*Q.W,Or.inl rfl,1,Or.inl rfl,O.vL,O.v9,fun j=>by simpa using O.qcW j,O.qaf,O.qek,O.qds,O.qbx,fun v=>let ⟨k,j,h⟩:=O.qee v;⟨k,j,fun _ m=>by simpa using h _ m⟩,Y.Q1,Y.Q3,Y.VA,Y.VV,Y.Vb,Y.QT,Y.QV,Y.Ve,Y.VB,Y.Vn,Y.Q4,Y.QO,Y.V4⟩
def vQ (Y:Qg O Q):Qc Y:=⟨(List.finRange Q.C).reverse,by simp,List.nodup_reverse.2 (List.nodup_finRange _),Y.QQ,fun _=>rfl,Y.QG,-(10*Q.W),Or.inr rfl,-1,Or.inr rfl,O.vG,O.qaa,fun j=>by simpa using O.qcX j,O.qac,O.qdt,O.qdu,O.qaW,fun v=>let ⟨k,j,h⟩:=O.qdc v;⟨k,j,fun _ m=>by simpa using h _ m⟩,Y.QJ,Y.QP,Y.Vj,Y.VI,Y.Q2,Y.QL,Y.QM,Y.Q7,Y.Vl,Y.Vd,Y.Vr,Y.QF,Y.VO⟩
abbrev KM (O:Qa G)(Q:Qn O n hn):=O.b (2*Q.J)+1
abbrev Vc (O:Qa G)(Q:Qn O n hn):=Qp G (KM O Q) n hn Q.C
abbrev V3 (O:Qa G)(Q:Qn O n hn):=Qd G (KM O Q) n hn Q.C
abbrev v6 (O:Qa G)(Q:Qn O n hn):Vc O Q:=jB G (KM O Q) n hn Q.C
abbrev sepGap (Q:Qn O n hn):ℕ:=50*Q.D
abbrev mb {a b:G}{r:ℕ}:=O.qO a b r
abbrev cm (O:Qa G):=O.qK
abbrev d9 (O:Qa G):=O.qJ
abbrev cA {α β}{a b:α}(f:α->β)(h:a=b):=congrArg f h
abbrev di:=O.jT
abbrev mc {a b:G}{r:ℕ}:=O.qa5 a b r
abbrev bm {a g:G}{r₁ r₂:ℕ}(h:r₁<=r₂)(hg:g∈O.qD a r₁):=O.jl a h hg
private lemma nb {u v g:G}{r₁ r₂:ℕ}(h:r₁+r₂< O.qH u v)(hg:g∈O.qD v r₂):g∉O.qD u r₁:=fun a=>by have:=mb.1 hg;have:=mb.1 a;have:=d9 O u g v;have:=cm O g v;omega
private lemma qd4 {u v g:G}{r₁ r₂:ℕ}(h:r₁+r₂< O.qH v u)(hg:g∈O.qD v r₂):g∉O.qD u r₁:=nb (by rwa[cm O]) hg
lemma t0 {v w u g:G}{r₁ r₂:ℕ}(h:r₁+r₂+O.qH v w< O.qH v u)(hg:g∈O.qD u r₂):g∉O.qD w r₁:=nb (by have:=d9 O v w u;have:=cm O w u;omega) hg
omit Q in private lemma cc {code:Qn O n hn}:0< code.r/\10*code.r< code.R/\0< code.R/\2∣code.D/\0< code.D/\100*code.R< code.D/\code.L=100*code.D/\code.J=100*code.L/\code.W=10^6/\code.K=1000:=by
 have:0< code.r:=by have:=code.qex;have:=code.hb;omega
 have:10*code.r< code.R:=by rw[code.hR];have:=code.hC;nlinarith
 exact⟨‹_›,‹_›,by omega,by rw[code.hD];exact⟨5*10^5*code.R,by ring⟩,by rw[code.hD];nlinarith,by rw[code.hD];nlinarith,code.hL,code.hJ,code.hW,code.hK⟩
omit Q in private lemma d2_eq {code:Qn O n hn}:2*(code.D/2)=code.D:=by have:=(cc (code:=code)).2.2.2.1;omega
private lemma c0 (Q:Qn O n hn):10*Q.r< Q.R/\100*Q.R< Q.D/\2*(Q.D/2)=Q.D/\Q.L=100*Q.D/\Q.J=100*Q.L/\Q.W=10^6:=let h:=cc (code:=Q);⟨h.2.1,h.2.2.2.2.2.1,d2_eq (code:=Q),Q.hL,Q.hJ,Q.hW⟩
abbrev fS1 (Q:Qn O n hn):=Q.jS
abbrev qV (Q:Qn O n hn):=Q.jn
abbrev dB (Q:Qn O n hn):=Q.jX
abbrev pf {x v} (h:Q.qA x v):=jq Q h
abbrev pn {x v} (h:¬Q.qA x v):=jr Q h
abbrev mf {x v w} (h:jN Q x v w):=vx Q h
abbrev md {x v w} (h:jN Q x v w):=vi Q h
abbrev mu {x v w₁ w₂} (a:jN Q x v w₁)(b:jN Q x v w₂):=vC Q a b
abbrev fl (x y u h):=Q.jJ x y u h
abbrev dl (x y u h):=Q.jL x y u h
private abbrev ec {x v w} (a:qU Q x v w)(b:qZ Q x v w):=jV Q a b
abbrev wo (x v b g h):=Q.jt x v b g h
abbrev io (x v q g h):=Q.jP x v q g h
abbrev dh (x v g h):=Q.jU x v g h
abbrev wf (x v b a c):=Q.jC x v b a c
abbrev wd (x v b a c):=Q.jD x v b a c
abbrev ib (x v q a c e):=Q.jQ x v q a c e
abbrev vn (a b:ℕ):=jY O a b
abbrev vs {a b:ℕ}(o:G)(h1:a<=O.qH 1 o)(h2:O.qH 1 o<=b):=vu O a b o h1 h2
lemma j2 {a g:G}(h:g∈O.qD a Q.R):g∈O.qD a (22*Q.R):=bm (by omega) h
lemma j0 {a g:G}(h:g∈O.qD a Q.R):g∈O.qD a (20*Q.R):=bm (by omega) h
lemma j1 {a g:G}(h:g∈O.qD a (20*Q.R)):g∈O.qD a (22*Q.R):=bm (by omega) h
lemma b4 {a g:G}(h:g∈O.qD a (20*Q.R)):g∈O.qD a (42*Q.R):=bm (by omega) h
lemma e3 {v w a b:G}(h:12*Q.D< O.qH v a)(h1:O.qH v w<=Q.D)(h2:O.qH a b<=Q.D):¬jF Q v w a b:=by simp[jF];have T:=d9 O;have:=T v w a;have:=T v b a;have:=T v w b;have:=T w b a;have:=cm O v w;have:=cm O b a;omega
lemma n1 {a b c d:G}:jF Q a b c d->jF Q c d a b:=by simp[jF,cm O a c,cm O a d,cm O b c,cm O b d];tauto
lemma n2 {v w a b g:G}{r:ℕ}(h:¬jF Q v w a b)(hr:r<=9*Q.D)(hg:g∈O.qD v r):g∉O.qD a Q.R/\g∉O.qD b Q.R:=by have:=c0 Q;simp[jF]at h;exact⟨qd4 (by omega) hg,qd4 (by omega) hg⟩
lemma bT {a b c:G}{r₁ r₂ r₃:ℕ}(h1:b∈O.qD a r₁)(h2:c∈O.qD b r₂)(hr:r₁+r₂<=r₃):c∈O.qD a r₃:=by have:=mb.1 h1;have:=mb.1 h2;have:=d9 O a b c;exact mb.2 (by omega)
lemma bT' {a b c:G}{r₁ r₂ r₃:ℕ}(h1:b∈O.qD a r₁)(h2:b∈O.qD c r₂)(hr:r₁+r₂<=r₃):c∈O.qD a r₃:=bT h1 (mc.1 h2) hr
omit [Group G] in
lemma qdW {x:G->Fin n}(hx:Qb hn x)(hz:qL hn x=0):x=qS hn:=by funext g;by_contra h;have:=(Set.ncard_pos hx).2 ⟨g,h⟩;simp[qL]at hz;omega
omit Q in private lemma rtU {code:Qn O n hn}{x:G->Fin n}{pts:ℤ->G}{p m:ℤ} (hm:0<=m):qI code x pts p m=(code.qB x (pts (p+m))).upper:=by simp[qI,qbn,hm,vl]
omit Q in private lemma rtL {code:Qn O n hn}{x:G->Fin n}{pts:ℤ->G}{p m:ℤ}(hm:m< 0):qI code x pts p m=(code.qB x (pts (p+(-1-m)))).lower:=by simp[qI,qbn,show¬0<=m by omega,vl]
lemma q1 (x:G->Fin n)(u:G):js Q x u=∑w∈(O.qD u Q.J).erase u,((jo Q x w).map (·.key)).getD 0:=by rw[<-q0];simp[js];exact Finset.sum_congr (by ext w;simp;tauto) fun w _=>by cases jo Q x w<;>rfl
private lemma qeF (c:Fin Q.C)(x:G->Fin n)(u:G):vF Q c x u=∑w∈(O.qD u Q.J).erase u,((jm Q c x w).map (·.key)).getD 0:=by rw[<-q0];simp[vF];exact Finset.sum_congr (by ext w;simp;tauto) fun w _=>by cases jm Q c x w<;>rfl
lemma q3 {x y:G->Fin n}{u:G}(hf:Q.qA x u↔ Q.qA y u)(hd:Q.qA y u->Q.qB x u=Q.qB y u):jo Q x u=jo Q y u:=by by_cases h:Q.qA y u<;>simp[pf,pn,hf,h,hd]
lemma q2 {x y:G->Fin n}{u:G}(ha:∀z∈O.qD u (20*Q.R),x z=y z):jo Q x u=jo Q y u:=q3 (fl x y u ha) fun _=>dl x y u fun _ h=>ha _ (j0 h)
lemma q4 {x y:G->Fin n}{u v:G}(hv:v∈(O.qD u Q.J).erase u)(hr:∀z∈(O.qD u Q.J).erase u,z≠ v->jo Q x z=jo Q y z):js Q x u+((jo Q y v).map (·.key)).getD 0=js Q y u+((jo Q x v).map (·.key)).getD 0:=by rw[q1,q1,<-Finset.add_sum_erase _ _ hv,<-Finset.add_sum_erase (a:=v) _ _ hv,Finset.sum_congr rfl fun _ c=>cA (fun o=>(o.map (·.key)).getD 0) (hr _ (Finset.mem_erase.1 c).2 (Finset.mem_erase.1 c).1)];simp[add_comm,add_left_comm]
private lemma qa8 {c:Fin Q.C}{x y:G->Fin n}{u:G}(hf:Q.qY x u c↔ Q.qY y u c)(hd:Q.qY y u c->Q.jv x u c=Q.jv y u c):jm Q c x u=jm Q c y u:=by by_cases h:Q.qY y u c<;>simp[jm,hf,h,hd]
variable {Y:Qg O Q}
abbrev Qc.QD (d:Qc Y)(x:G->Fin n):=d.QA (Y.P x)
abbrev Qc.step (d:Qc Y)(x:G->Fin n):=d.QD^[Q.K] (d.QA (d.Qx x))
lemma qbP (x:G->Fin n):(qc4 Y).step x=Y.F x:=(Y.VZ x).symm
omit Y in lemma revDir_finv_succ {lay:Qg O Q}(t:ℕ)(x:G->Fin n):lay.Qt^[t+1] x=(vQ lay).Qx ((vQ lay).step^[t] (lay.QG ((lay.P∘lay.QG)^[Q.K] x))):=by
 have a:∀y,(vQ lay).step y=lay.QG ((lay.P∘lay.QG)^[Q.K] ((vQ lay).Qx y)):=fun y=>(qcI lay.QG lay.P Q.K _).symm;induction t generalizing x with|zero=>exact lay.QZ x|succ t h=>rw[iterate_succ_apply,h (lay.Qt x),iterate_succ_apply,a,lay.QZ x];rfl
lemma Qc.vO (d:Qc Y)(u v:G):d.bus u-d.bus v<=O.qH u v:=by have:=d.qeG u v;omega
private lemma qcz {d:Qc Y}{u v:G}{k:ℕ}(h:d.bus u+(k:ℤ)< d.bus v):k< O.qH u v:=by have:=d.vO v u;have:=cm O u v;omega
private lemma qef {v u w t g:G}{r:ℕ}(hJ:Q.J< O.qH u w)(hu:O.qH v u<=Q.R)(ht:O.qH w t<=Q.L+Q.R)(hg:O.qH v g<=r)(hr:r<=50*Q.L):g≠ t/\g≠ Q.jp w .upper:=by
 have:=c0 Q;have f:∀a,O.qH w a<=Q.L+Q.R->g≠ a:=fun a ha e=>by{subst e;have:=d9 O u v g;have:=d9 O u g w;have:=cm O v u;have:=cm O w g;omega};exact⟨f t ht,f _ (le_trans (Q.vo w .upper) (by omega))⟩
lemma Qc.qe0 (d:Qc Y)(i j:ℤ):O.qH (O.z (d.sign*i)) (O.z (d.sign*j))=(i-j).natAbs:=by rw[O.qcf];rcases d.qff with h|h<;>(simp[h];try omega)
lemma Qc.qer (d:Qc Y)(v:G)(i j:ℕ):O.qH (d.ray v i) (d.ray v j)=(i-j:ℤ).natAbs:=by
 apply le_antisymm
 {wlog hij:i<=j generalizing i j
  {rw[cm O,<-neg_sub (j:ℤ) i,Int.natAbs_neg];exact this j i (le_of_not_ge hij)}
  obtain⟨m,rfl⟩:=Nat.exists_eq_add_of_le hij;rw[show ((i:ℤ)-((i+m:ℕ):ℤ)).natAbs=m by omega];clear hij
  induction m with|zero=>simp[O.vf]| succ m ih=>have:=d9 O (d.ray v i) (d.ray v (i+m)) (d.ray v (i+m+1));rw[d.qeU]at this;simpa[Nat.add_assoc]using le_trans this (Nat.add_le_add_right ih 1)}
 {have h:=d.qeG (d.ray v i) (d.ray v j);rw[d.qcC,d.qcC]at h;rwa[show (d.bus v+i-(d.bus v+j)).natAbs=(i-j:ℤ).natAbs by congr 1;omega]at h}
lemma Qc.V2 (d:Qc Y):d.Qx (qS hn)=qS hn:=by rw[d.V8];induction d.qba with|nil=>rfl|cons c _ h=>unfold qW at h ⊢;simp[List.foldl_cons,Y.Vk,h]
lemma Qc.VW (d:Qc Y):Qe hn d.Qx:=by rw[show d.Qx=qW Q Y.Qf d.qba from funext d.V8];induction d.qba with|nil=>exact qax hn|cons c _ h=>exact ju hn h (Y.Qy c)
lemma Qc.qeI (d:Qc Y):d.step (qS hn)=qS hn:=by
 have a:d.QD (qS hn)=qS hn:=by simp[QD,Y.Vq,d.Q4]
 have c:∀k,d.QD^[k] (qS hn)=qS hn:=Nat.rec rfl fun _ h=>by rw[iterate_succ_apply,a,h]
 simp[step,d.V2,d.Q4,c]
lemma Qc.qd7 (d:Qc Y):Qe hn d.step:=ju hn (jW hn (ju hn d.VF Y.Qr) Q.K) (ju hn d.VF d.VW)
lemma step_decomp {D:ℕ}(hDe:2∣D)(hD0:0< D):∀gap:ℕ,D<=gap->∃st:List ℕ,(∀s∈st,D/2<=s/\s<=D)/\st.sum=gap:=fun gap=>by
 induction gap using Nat.strongRecOn with|ind gap ih=>
 intro hg;by_cases h1:gap<=D+D/2;{exact⟨[D/2,gap-D/2],fun _ h=>by simp at h;rcases h with rfl|rfl<;>omega,by simp;omega⟩}
 by_cases h2:gap<=2*D;{exact⟨[D,gap-D],fun _ h=>by simp at h;rcases h with rfl|rfl<;>omega,by simp;omega⟩}
 obtain⟨r,a,c⟩:=ih (gap-D) (by omega) (by omega);exact⟨D::r,fun _ h=>by simp at h;exact h.elim (fun e=>by subst e;exact⟨by omega,le_rfl⟩) (a _),by simp[c];omega⟩
structure Qm (d:Qc Y)(Z:ℤ->G)(pm:ℤ):Prop where
 step_lo:∀i:ℤ,pm<=i->Q.D/2<=O.qH (Z i) (Z (i+1))
 step_hi:∀i:ℤ,pm<=i->O.qH (Z i) (Z (i+1))<=Q.D
 h_step:∀i:ℤ,pm<=i->(Q.D/2:ℤ)<=d.bus (Z (i+1))-d.bus (Z i)
lemma Qm.qbp {d:Qc Y}{Z:ℤ->G}{pm:ℤ}(hc:Qm d Z pm){i j:ℤ}(hi:pm<=i)(hij:i<=j):d.bus (Z i)+(j-i)*((Q.D/2:ℕ):ℤ)<=d.bus (Z j):=by
 obtain⟨m,a⟩:=Int.eq_ofNat_of_zero_le (show 0<=j-i by omega);rw[show j=i+m by omega,show i+(m:ℤ)-i=m by omega];clear a hij
 induction m with|zero=>simp|succ m h=>have:=hc.h_step (i+m) (by omega);rw[show i+((m+1:ℕ):ℤ)=(i+(m:ℤ))+1 by push_cast;ring];push_cast at h ⊢;linarith [by omega]
lemma q5 {d:Qc Y}{Z:ℤ->G}{pm:ℤ}(hc:Qm d Z pm){i j:ℤ}(hi:pm<=i)(hj:pm<=j):(i-j).natAbs*(Q.D/2)<=O.qH (Z i) (Z j):=by
 wlog hij:i<=j generalizing i j;{rw[cm O,<-neg_sub j i,Int.natAbs_neg];exact this hj hi (le_of_not_ge hij)}
 have hb:=hc.qbp hi hij;have hl:=d.vO (Z j) (Z i);have:=cm O (Z i) (Z j);exact_mod_cast show ((i-j).natAbs:ℤ)*((Q.D/2:ℕ):ℤ)<=O.qH (Z i) (Z j) by rw[show ((i-j).natAbs:ℤ)=j-i by omega];linarith
lemma q7 {d:Qc Y}{Z:ℤ->G}{pm:ℤ}(hc:Qm d Z pm){i j:ℤ}(hi:pm<=i)(hj:pm<=j)(hne:i≠ j):Q.D/2<=O.qH (Z i) (Z j):=le_trans (Nat.le_mul_of_pos_left _ (show 1<=(i-j).natAbs by omega)) (q5 hc hi hj)
def vz (d:Qc Y)(a i:ℤ):G:=O.z (d.sign*(a+i*Q.D))
lemma qan (d:Qc Y)(a pm:ℤ):Qm d (vz d a) pm:=by have h:∀i:ℤ,O.qH (vz d a i) (vz d a (i+1))=Q.D:=fun i=>by{rw[vz,vz,d.qe0,show a+i*Q.D-(a+(i+1)*Q.D)=-(Q.D:ℤ) by ring,Int.natAbs_neg,Int.natAbs_natCast]};exact⟨fun i _=>by rw[h];omega,fun i _=>by rw[h],fun i _=>by rw[vz,vz,d.qec,d.qec];ring_nf;omega⟩
lemma e4 {x:G->Fin n}{v w g:G}(hv:g∉O.qD v Q.R)(hw:g∉O.qD w Q.R):qQ Q x v w g=x g:=by simp[qQ];split_ifs;{rw[io _ _ _ _ hw,wo _ _ _ _ hv]};exact(dh _ _ _ hw).trans (wo _ _ _ _ hv);rfl
lemma e5 {x y:G->Fin n}{v w:G}(C:Q.D/2<=O.qH v w/\O.qH v w<=Q.D)(J:∀u,(u∈O.qD v (20*Q.R)\/u∈O.qD w (20*Q.R))->x u=y u):let B:=O.qD;let R:=Q.R;let A:=qQ Q
 (qU Q x v w↔ qU Q y v w)/\(qZ Q x v w↔ qZ Q y v w)/\∀g,(g∈B v R\/g∈B w R)->A x v w g=A y v w g:=by
 let B:=O.qD;let R:=Q.R;let K:=Q.qB;let F:=Q.qA;let z:=z0 hn;let V:=qV Q;let Δ:=cm O w v;have:=c0 Q;have d:=fl x y v fun u h=>J u (Or.inl h);have p:=fl x y w fun u h=>J u (Or.inr h);have j:=dl x y v fun u h=>J u (Or.inl (j0 h));have s:=dl x y w fun u h=>J u (Or.inr (j0 h));have i:qU Q x v w↔ qU Q y v w:=by simp[qU,d,j,B,R,z,z0,show (∀u∈B w (20*R),x u=z)↔(∀u∈B w (20*R),y u=z) from forall_congr' fun u=>imp_congr_right fun h=>by rw[J u (Or.inr h)]]
 have m:qZ Q x v w↔ qZ Q y v w:=by simp[qZ,d,p,j,s,B,R,z,z0,show (∀u∈B w (20*R),u∉B w R->x u=z)↔(∀u∈B w (20*R),u∉B w R->y u=z) from forall_congr' fun u=>imp_congr_right fun h=>imp_congr_right fun _=>by rw[J u (Or.inr h)]]
 have k:∀(a b:V3 O Q),a.Valid O Q.D Q.L->b.Valid O Q.D Q.L->F y v->(K x v=K y v->a=b)->∀g∈B v R,Q.qT x v a g=Q.qT y v b g:=fun a b N o0 E q_ g hg=>Q.vS _ _ v (wf _ _ _ (d.2 E) N) (wf _ _ _ E o0) (by rw[wd _ _ _ (d.2 E) N,wd _ _ _ E o0,q_ j]) g hg
 refine⟨i,m,fun g hg=>?_⟩;simp[qQ,i,m];split_ifs with e c
 {rcases hg with a|b
  {have o:=nb (u:=w) (r₁:=R) (r₂:=R) (by have:=Δ;omega) a;rw[io _ _ _ _ o,io _ _ _ _ o];exact k _ _ ((V x v (d.2 e.1)).jR (by rwa[di])) ((V y v e.1).jR (by rwa[di])) e.1 (fun q=>cA (fun b=>b.jR (v⁻¹*w)) q) g a}
  {have f:=Δ;have l:∀t,(∀u∈B w (20*R),t u=z)->∀u∈B w (20*R),Q.qT t v ((K t v).jR (v⁻¹*w)) u=z:=fun t h u P=>by rw[wo _ _ _ _ (nb (by omega) P)];exact h u P
   have H:=ib _ w (w⁻¹*v) (l x (i.2 e).2.2.2.2) (by rw[di,f];exact C.1) (by rw[di,f];exact C.2)
   have I:=ib _ w (w⁻¹*v) (l y e.2.2.2.2) (by rw[di,f];exact C.1) (by rw[di,f];exact C.2)
   exact Q.vS _ _ w H.1 I.1 (by rw[H.2,I.2]) g b}}
 {rcases hg with a|b
  {have o:=nb (u:=w) (r₁:=R) (r₂:=R) (by have:=Δ;omega) a;rw[dh _ _ _ o,dh _ _ _ o];exact k _ _ (V x v (d.2 c.1)).jI (V y v c.1).jI c.1 (fun q=>cA Qd.jI q) g a}
  {rw[dB Q _ _ _ b,dB Q _ _ _ b]}}
 {exact J g (hg.imp j0 j0)}
lemma q8 {x:G->Fin n}{v w h:G}(hs:Qo Q x v w)(hn':O.qH h v<=9*Q.D\/O.qH h w<=9*Q.D):Y.P x h=qQ Q x v w h:=by
 by_cases c:h∈O.qD v Q.R\/h∈O.qD w Q.R;{exact Y.Qq x v w hs h c};rw[Y.Qu x h fun f i j k=>by
 by_cases e:f=v;{subst e;exact c (mu j.1 hs.1▸k)};have g:=hs.2.2.1 f i e j.1;have d:¬jF Q w v f i:=by simp[jF]at g ⊢;tauto
 have b:=(hn'.imp (fun a=>mb.2 (cm O v h▸a)) (fun a=>mb.2 (cm O w h▸a))).elim (n2 g le_rfl) (n2 d le_rfl);exact k.elim b.1 b.2]
 push Not at c;exact(e4 c.1 c.2).symm
lemma Vg {x:G->Fin n}{v w:G}(hs:Qo Q x v w):Q.qA (Y.P x) v:=by
 have:=c0 Q;have hd:=md hs.1;rw[fl _ (qQ Q x v w) v fun h hh=>q8 hs (Or.inl (cm O v h▸mb.1 hh|>fun t=>by omega))]
 rcases hs.2.1 with e|c;{rw[fl _ (Q.qT x v ((Q.qB x v).jR (v⁻¹*w))) v fun _ h=>by simp[qQ,e];exact io _ _ _ _ (qd4 (by omega) h)];exact wf x v _ e.1 ((qV Q x v e.1).jR (by rwa[di]))}
 {rw[fl _ (Q.qT x v ((Q.qB x v).jI)) v fun _ h=>by simp[qQ,if_neg (fun h=>ec h c),c];exact dh _ _ _ (qd4 (by omega) h)];exact wf x v _ c.1 (qV Q x v c.1).jI}
lemma VP {x:G->Fin n}{v w:G}(hs:Qo Q x v w)(he:qU Q x v w):Q.qA (Y.P x) w:=by
 have:=c0 Q;have a:=md hs.1;rw[fl _ (qQ Q x v w) w fun h hh=>q8 hs (Or.inr (cm O w h▸mb.1 hh|>fun t=>by omega))];simp[qQ,he]
 exact(ib _ w (w⁻¹*v) (fun _ h=>(wo _ _ _ _ (nb (by omega) h)).trans (he.2.2.2.2 _ h)) (by rw[di,cm O];exact a.1) (by rw[di,cm O];exact a.2)).1
lemma Qc.VX (d:Qc Y){x:G->Fin n}{w:G}(hw:Q.jE x w):∃w',Q.jE (d.QD x) w'/\O.qH w w'<=Q.D:=by
 let S:=O.qH;let T:=d9 O;let C:=cm O;let B:=O.qD;let L:=Q.qaO;let V:=qV Q;by_cases f:Q.jE (Y.P x) w;{exact⟨w,(d.QU _ w).2 f,by rw[O.vf];omega⟩}
 have⟨g,hg,hn'⟩:∃g∈B w Q.r,Y.P x g≠ x g:=by by_contra h;push Not at h;exact f ((L _ _ w h).2 hw)
 obtain⟨v,w₀,hs,gv⟩:=Y.QC hn';have:=c0 Q;have o:=md hs.1;have i:∀h∈B w Q.r,Y.P x h=qQ Q x v w₀ h:=fun h hh=>q8 hs (by{have:=mb.1 hg;have:=mb.1 hh;exact gv.elim (fun a=>Or.inl (by have:=mb.1 a;have:=T h w g;have:=T h g v;have:=C h w;have:=C w g;have:=C g v;omega)) (fun a=>Or.inr (by have:=mb.1 a;have:=T h w g;have:=T h g w₀;have:=C h w;have:=C w g;have:=C g w₀;omega))})
 rcases hs.2.1 with e|c
 {exfalso;apply f;have k:∀h∈B w Q.r,h∉B w₀ Q.R:=fun h hh=>by{obtain⟨q,m,j⟩:=Q.jO x x w (by simp) hw;have:=mb.1 m;have:20*Q.R< S w₀ q:=by{by_contra l;exact j (e.2.2.2.2 q (mb.2 (by dsimp[S]at l;omega)))};exact nb (by dsimp[S]at this;have:=T w₀ w q;omega) hh};rw[L _ _ w i,L _ (Q.qT x v ((Q.qB x v).jR (v⁻¹*w₀))) w fun _ h=>by{simp[qQ,e];exact io _ _ _ _ (k _ h)}];exact(Q.vh x v _ w e.1 ((V x v e.1).jR (by rwa[di]))).2 hw}
 {have⟨_,a,b⟩:∃h∈B w Q.r,h∈B w₀ Q.R:=by by_contra no;push Not at no;apply f;rw[L _ _ w i,L _ (Q.qT x v ((Q.qB x v).jI)) w fun _ h=>by simp[qQ,if_neg (fun h=>ec h c),c];exact dh _ _ _ (no _ h)];exact(Q.vh x v _ w c.1 (V x v c.1).jI).2 hw
  exact⟨v,(d.QU _ v).2 (fS1 Q _ v (Vg hs)),by rw[Q.qbe x w₀ w c.2.2.2.2.1 (bT' b a (by omega)) hw,C];exact o.2⟩}
lemma Qc.VY (d:Qc Y){x:G->Fin n}{q:G}(hq:x q≠ z0 hn):d.QD x q≠ z0 hn\/∃w',Q.jE (d.QD x) w'/\O.qH q w'<=Q.D+Q.R:=by
 let C:=cm O;by_cases e:Y.P x q=z0 hn
 {right;obtain⟨v,w₀,hs,hm⟩:=Y.QC (by rw[e];exact hq.symm);have hd:=md hs.1
  exact⟨v,(d.QU _ v).2 (fS1 Q _ v (Vg hs)),hm.elim (fun a=>by have:=mb.1 a;have:=C v q;omega) (fun a=>by have:=mb.1 a;have:=d9 O q w₀ v;have:=C q w₀;have:=C w₀ v;omega)⟩}
 {by_cases c:d.QD x q≠ z0 hn;{exact Or.inl c}
  right;push Not at c;have⟨v,hv,qv⟩:∃v,Q.qA (Y.P x) v/\q∈O.qD v Q.R:=by by_contra no;push Not at no;exact e (by rw[<-d.Vo (Y.P x) q no];exact c)
  have:=mb.1 qv;exact⟨v,(d.QU _ v).2 (fS1 Q _ v hv),by have:=C v q;omega⟩}
lemma QR {y:G->Fin n}(S:Finset G)(hS:∀u∈S,Q.jE (Y.P y) u/\¬Q.jE y u):∃f:G->G,Set.InjOn f S/\∀u∈S,jN Q y (f u) u/\Q.qA y (f u)/\O.qH (f u) u<=Q.D:=by
 have c:∀u,u∈S->∃v,jN Q y v u/\Q.qA y v/\O.qH v u<=Q.D:=fun u h=>let ⟨v,hp,_,hd,he,_⟩:=Y.VC (hS u h).1 (hS u h).2;⟨v,hp,he.1,hd⟩;refine⟨fun u=>if h:u∈S then(c u h).choose else u,fun a d b hb e=>?_,fun u hu=>by simp[hu];exact(c u hu).choose_spec⟩
 simp at d hb;simp[d,hb]at e;exact mu (c a d).choose_spec.1 (e▸(c b hb).choose_spec.1)
omit Q in def RecOk {code:Qn O n hn}(r:Vc O code):Prop:=Qi O (code.D/2) code.D r.jk/\∀c:Fin code.C,Qi O 0 code.L (r.exch c).instr
lemma vI:RecOk (code:=Q) (v6 O Q):=⟨vn _ _,fun _=>vn _ _⟩
lemma e6 {y r':G->Fin n}{v:G}(a1:Qb hn y)(a2:∀g,g∉O.qD v Q.R->r' g=y g)(a3:∀g∈O.qD v Q.R,r' g=z0 hn):Qb hn r'/\qL hn r'+((O.qD v Q.R).filter fun g=>@decide (y g≠ z0 hn) (Cd _)).card=qL hn y:=by
 let s:Set G:=O.qD v Q.R;have c:jw hn y\s=jw hn r':=by ext g;simp[s,jw];exact⟨fun⟨a,b⟩=>by rwa[a2 g b],fun a=>let b:g∉O.qD v Q.R:=fun h=>a (a3 g h);⟨by rwa[<-a2 g b],b⟩⟩
 have d:jw hn y∩s=(((O.qD v Q.R).filter fun g=>@decide (y g≠ z0 hn) (Cd _)):Set G):=by ext g;simp[s,jw,Set.mem_inter_iff,and_comm]
 refine⟨by change (jw hn r').Finite;rw[<-c];exact a1.sdiff,?_⟩
 rw[qL,qL,show jw hn y=(jw hn y\s)∪(jw hn y∩s) from (Set.sdiff_union_inter _ _).symm,Set.ncard_union_eq (Set.disjoint_left.2 fun _ a b=>a.2 b.2) a1.sdiff (a1.inter_of_left _),c,d,Set.ncard_coe_finset]
lemma qdx {y vT:G->Fin n}{v:G}{k:ℕ}(a1:Qb hn y)(o:∀g,g∉O.qD v Q.R->vT g=y g)(a2:∀g∈O.qD v Q.R,vT g=z0 hn)(hin:((O.qD v Q.R).filter fun g=>@decide (y g≠ z0 hn) (Cd _)).card=k):Qb hn vT/\qL hn vT+k=qL hn y:=hin▸e6 a1 o a2
lemma qdf {rm:G->Fin n}{v q:G}{u:Vc O Q}(A:Qb hn rm)(B:∀g∈O.qD v (20*Q.R),rm g=z0 hn)(C:Q.D/2<=O.qH 1 q)(E:O.qH 1 q<=Q.D) (F:RecOk (code:=Q) u) (H:u.jx=false)(I:∀c,u.cargo c=z0 hn):let y:=Q.qT (Q.qX rm v q) v ⟨true,some q,none,u,v6 O Q⟩;Qb hn y/\qL hn y=qL hn rm+Q.M:=by
 let b:V3 O Q:=⟨true,some q,none,u,v6 O Q⟩;let y:=Q.qT (Q.qX rm v q) v b;have h:b.Valid O Q.D Q.L:=⟨vs _ C E,vn _ _,F.1,vI.1,F.2,vI.2⟩;have e:=(ib rm v q B C E).1;have a:∀g,g∉O.qD v Q.R->y g=rm g:=fun _ h=>(wo _ _ _ _ h).trans (io _ _ _ _ h);have d:=(A.union (O.qD v Q.R).finite_toSet).subset fun g hg=>if hb:g∈O.qD v Q.R then Or.inr hb else Or.inl (by change rm g≠ z0 hn;rwa[<-a g hb])
 have f:=e6 d (fun _ h=>(a _ h).symm) (fun g hg=>B g (j0 hg));have hc:((O.qD v Q.R).filter fun g=>@decide (y g≠ z0 hn) (Cd _)).card=Q.M:=by rw[Q.vD y v (wf _ _ _ e h),wd _ _ _ e h];simp[b,H,I,jB]
 exact⟨d,by have:=f.2;change qL hn rm+_=_ at this;rw[hc]at this;exact this.symm⟩
def qaV (Q:Qn O n hn)(Z:ℤ->G)(p:ℤ)(g:G):Prop:=∃i:ℤ,p<=i/\g∈O.qD (Z i) Q.R
def QE (Q:Qn O n hn)(Z:ℤ->G)(p:ℤ)(x:G->Fin n):Prop:=∀m:ℤ,2<=m->m< Q.W->(qI Q x Z p m).jk=none
noncomputable def q9 (Z:ℤ->G)(p i:ℤ)(u l:Vc O Q):G->Fin n:=let v:=Z i;let q:=v⁻¹*Z (i+1);Q.qT (Q.qX (qS hn) v q) v ⟨decide (i=p),some q,if i=p then none else some (v⁻¹*Z (i-1)),u,l⟩
lemma z2 {d:Qc Y}{Z:ℤ->G}{p i:ℤ}(hc:Qm d Z p)(hi:p<=i){u l:Vc O Q} (hu:RecOk (code:=Q) u) (hl:RecOk (code:=Q) l):(∀g,g∉O.qD (Z i) Q.R->q9 Z p i u l g=z0 hn)/\Q.qA (q9 Z p i u l) (Z i)/\Q.qB (q9 Z p i u l) (Z i)=⟨decide (i=p),some ((Z i)⁻¹*Z (i+1)),if i=p then none else some ((Z i)⁻¹*Z (i-1)),u,l⟩:=by
 let a:=Z i;let q:=a⁻¹*Z (i+1);have f:Q.D/2<=O.qH 1 q:=by rw[di];exact hc.step_lo i hi
 have h:O.qH 1 q<=Q.D:=by rw[di];exact hc.step_hi i hi
 have g0:=(ib (qS hn) a _ (fun _ _=>rfl) f h).1;have c:Qi O (Q.D/2) Q.D (if i=p then none else some (a⁻¹*Z (i-1))):=by
  split_ifs with e;{exact vn _ _};exact vs _ (by dsimp[a];rw[di,cm O];simpa[show i-1+1=i by omega]using hc.step_lo (i-1) (by omega)) (by dsimp[a];rw[di,cm O];simpa[show i-1+1=i by omega]using hc.step_hi (i-1) (by omega))
 let b:V3 O Q:=⟨decide (i=p),some q,if i=p then none else some (a⁻¹*Z (i-1)),u,l⟩;have j:b.Valid O Q.D Q.L:=⟨vs _ f h,c,hu.1,hl.1,hu.2,hl.2⟩;exact⟨fun _ k=>(wo _ _ _ _ k).trans (io _ _ _ _ k),wf _ _ _ g0 j,wd _ _ _ g0 j⟩
structure Qj (d:Qc Y)(rm:G->Fin n)(Z:ℤ->G)(p:ℤ)(x:G->Fin n):Prop where
 ch:Qm d Z p
 onCh:qaD Q x Z p
 fin:Qb hn rm
 agr:∀g,¬qaV Q Z p g->x g=rm g
 miss:∀i,p<=i->∀g∈O.qD (Z i) (22*Q.R),rm g=z0 hn
 sep:∀v,Q.qA rm v->∀i,p<=i->50*Q.D< O.qH v (Z i)
lemma z6 {d:Qc Y}{Z:ℤ->G}{p i:ℤ}{v:G}(hc:Qm d Z p)(hi:p+Q.W<=i)(hv:d.bus v<=d.bus (Z p)+10*Q.J):Q.J< O.qH v (Z i):=by
 have hb:=hc.qbp le_rfl (show p<=i by omega);have hl:=d.vO (Z i) v;have:=cm O v (Z i);have:=c0 Q
 have:(Q.W:ℤ)*((Q.D/2:ℕ):ℤ)<=(i-p)*((Q.D/2:ℕ):ℤ):=by nlinarith
 have:11*(Q.J:ℤ)<(Q.W:ℤ)*((Q.D/2:ℕ):ℤ):=by rw[Q.hJ,Q.hL,Q.hW];omega
 omega
lemma z9 {x:G->Fin n}{Z:ℤ->G}{p i:ℤ}(hl:QE Q Z p x)(a:p+2<=i)(b:i< p+Q.W):(Q.qB x (Z i)).upper.jk=none:=by have:=hl (i-p) (by omega) (by omega);rwa[rtU (by omega),show p+(i-p)=i by omega]at this
lemma i0 {d:Qc Y}{Z:ℤ->G}{p:ℤ}{y:G->Fin n}(hc:Qm d Z p)(hp:∀i,p<=i->Q.qA y (Z i))
 (hd:∀i,p<=i->let b:=Q.qB y (Z i);b.isHead=decide (i=p)/\b.jM=some ((Z i)⁻¹*Z (i+1))/\b.jH=if i=p then none else some ((Z i)⁻¹*Z (i-1))):qaD Q y Z p:=⟨fun i j c e a f=>by have:=q7 hc c e a;have:=c0 Q;rw[f,O.vf]at *;omega,hp,fun i h=>(hd i h).1,fun i h=>(hd i h).2.1,fun i h=>(hd i h).2.2⟩
section S1
variable {d:Qc Y}{r x:G->Fin n}{Z:ℤ->G}{p:ℤ}
lemma f3 {v w:G}{b:V3 O Q}(hd:Q.D/2<=O.qH v w)(hf:Q.qA x v)(hb:b.Valid O Q.D Q.L)(fr:∀g,(g∈O.qD v Q.R\/g∈O.qD w Q.R)->Y.P x g=qQ Q x v w g)(nr:∀g,¬(g∈O.qD v Q.R\/g∈O.qD w Q.R)->(O.qH g v<=9*Q.D\/O.qH g w<=9*Q.D)->Y.P x g=x g)(wr:∀g∈O.qD v Q.R,qQ Q x v w g=Q.qT x v b g):Q.qA (Y.P x) v/\Q.qB (Y.P x) v=b:=by
 have:=c0 Q;have a:∀g∈O.qD v (20*Q.R),Y.P x g=Q.qT x v b g:=fun g hg=>if hi:g∈O.qD v Q.R then by rw[fr g (Or.inl hi),wr g hi] else by rw[nr g (fun h=>h.elim hi fun c=>qd4 (by omega) hg c) (Or.inl (by have:=mb.1 hg;have:=cm O v g;omega)),wo _ _ _ _ hi]
 exact⟨(fl _ _ _ a).2 (wf _ _ _ hf hb),by rw[dl _ _ _ fun _ h=>a _ (j0 h),wd _ _ _ hf hb]⟩
section S2
variable (s:Qj d r Z p x)
include s
lemma z3 (v:G):Q.qA x v↔ Q.qA r v\/∃i,p<=i/\v=Z i:=by
 let T:=d9 O;have:=c0 Q;constructor
 {intro hv;by_cases o:∃i,p<=i/\v=Z i;{exact Or.inr o}
  left;by_cases f:∀i,p<=i->21*Q.R< O.qH v (Z i);{exact(fl x r v fun _ g'=>s.agr _ fun⟨i,k,gi⟩=>nb (by have:=f i k;omega) gi g').1 hv}
  exfalso;push Not at f;obtain⟨i,k,hd⟩:=f;have:=Q.qb1 x v (Z i) hv (s.onCh.2.1 i k) fun h=>o ⟨i,k,h⟩;obtain⟨q,a,d⟩:=Q.jO x x v (by simp) (fS1 Q x v hv);have:=mb.1 a
  have e:¬qaV Q Z p q:=by rintro⟨j,hj,qj⟩;by_cases c:j=i;{subst c;exact qd4 (by omega) a qj};have:=q7 s.ch hj k c;have:=mb.1 qj;have:=T (Z j) v (Z i);have:=T (Z j) q v;have:=cm O v q;omega
  exact d (by rw[s.agr q e];exact s.miss i k q (mb.2 (by have:=T (Z i) v q;have:=cm O (Z i) v;omega)))}
 {rintro (r9|⟨i,k,rfl⟩);{exact(fl x r v fun _ g'=>s.agr _ fun⟨i,k,gi⟩=>nb (by have:=s.sep v r9 i k;omega) gi g').2 r9};exact s.onCh.2.1 i k}
lemma z4 {v:G}(hv:Q.qA r v):Q.qB x v=Q.qB r v:=dl x r v fun _ h=>s.agr _ fun⟨i,hi,gi⟩=>nb (by have:=s.sep v hv i hi;have:=c0 Q;omega) gi h
lemma z5 {i:ℤ}(hi:p<=i):¬Q.qA r (Z i):=fun h=>by
 obtain⟨q,c,a⟩:=Q.jO r r (Z i) (by simp) (fS1 Q r _ h);exact a (s.miss i hi q (bm (by have:=c0 Q;omega) c))
lemma z7 {i:ℤ}(hi:p+2<=i)(w:G):¬Qo Q x (Z i) w:=fun h=>by
 let o0:=s.onCh.2;rcases h.2.1 with e|c;{have:=e.2.1;rw[o0.2.1 i (by omega)]at this;simp[show i≠ p by omega]at this}
 have a:=o0.2.2.2 i (by omega);rw[c.2.2.1,if_neg (show i≠ p by omega)]at a
 have d:w=Z (i-1):=by have:=Option.some.inj a;simpa[mul_assoc]using cA (Z i*·) this
 rw[d]at c;have:=c.2.2.2.2.2.1;rw[o0.2.1 (i-1) (by omega)]at this;simp[show i-1≠ p by omega]at this
lemma z8 {i:ℤ}{v w w':G}(hr:Q.qA r v)(hi:p<=i)(hd:O.qH v w<=Q.D)(hd':O.qH (Z i) w'<=Q.D):¬jF Q v w (Z i) w':=e3 (by have:=s.sep v hr i hi;omega) hd hd'
lemma k0 {u:G}(h0:∀i,p<=i->Z i∈O.qD u Q.J->Z i≠ u->((jo Q x (Z i)).map (·.key)).getD 0=0):js Q x u=js Q r u:=by
 rw[q1,q1];refine Finset.sum_congr rfl fun z c=>?_;rw[Finset.mem_erase]at c;by_cases o:∃i,p<=i/\z=Z i;{obtain⟨i,a,rfl⟩:=o;rw[h0 i a c.2 c.1,pn (z5 s a)];rfl};exact cA (fun o=>(o.map (·.key)).getD 0) (q3 ⟨fun d=>((z3 s z).1 d).elim id fun⟨i,a,e⟩=>(o ⟨i,a,e⟩).elim,fun f=>(z3 s z).2 (Or.inl f)⟩ (z4 s))
lemma e7 {u:G}(hlo:∀v,Q.qA r v->d.bus v<=d.bus (Z p)+10*Q.J)(hu:Q.qA r u)(hn0:∀i,p<=i->i< p+Q.W->Z i≠ u->((jo Q x (Z i)).map (·.key)).getD 0=0):js Q x u=js Q r u:=k0 s fun i a hb c=>hn0 i a (by by_contra h;push Not at h;have:=z6 s.ch h (hlo u hu);have:=mb.1 hb;omega) c
lemma k2 {i:ℤ}(hi:p<=i)(no:∀j w,p<=j->Qo Q x (Z j) w->∀g∈O.qD (Z i) (20*Q.R),g∉O.qD (Z j) Q.R/\g∉O.qD w Q.R):Q.qA (Y.P x) (Z i)/\Q.qB (Y.P x) (Z i)=Q.qB x (Z i):=by
 have:=c0 Q;have a:∀g∈O.qD (Z i) (20*Q.R),Y.P x g=x g:=fun g hg=>Y.Qu x g fun v w c d=>by{rcases (z3 s v).1 (mf c.1) with r9|⟨j,hj,rfl⟩;{have:=s.sep v r9 i hi;have:=(md c.1).2;exact d.elim (nb (by omega) hg) (t0 (v:=v) (by omega) hg)};exact d.elim (no j w hj c g hg).1 (no j w hj c g hg).2};exact⟨(fl _ _ _ a).2 (s.onCh.2.1 i hi),dl _ _ _ fun _ h=>a _ (j0 h)⟩
lemma p2:∀i,p<=i->∀g∈O.qD (Z i) (22*Q.R),Y.P r g=z0 hn:=fun i c g a=>by
 have:=c0 Q;rw[Y.Qu r g fun v w d e=>by have:=s.sep v (mf d.1) i c;have:=(md d.1).2;exact e.elim (nb (by omega) a) (t0 (v:=v) (by omega) a)];exact s.miss i c g a
lemma e8 {q:ℤ}{v w w':G}(hq:p<=q)(hW:p+Q.W<=q)(hd:O.qH v w<=Q.D)(hv:O.qH v (Z p)<=Q.D)(hd':O.qH (Z q) w'<=Q.D):¬jF Q v w (Z q) w':=by
 have:=c0 Q;have k:=le_trans (Nat.mul_le_mul_right _ (by omega:Q.W<=(p-q).natAbs)) (q5 s.ch le_rfl hq);rw[Q.hW]at k
 have:=d9 O (Z p) v (Z q);have:=cm O (Z p) v;exact e3 (by omega) hd hd'
omit s in lemma e9 (cl:QE Q Z p x) (u0:qI Q x Z p 0=v6 O Q) (h2:(qI Q x Z p 2).jk=none) {i:ℤ} (hi:p<=i) (ne:i≠ p+1)(hw:i< p+Q.W):(Q.qB x (Z i)).upper.jk=none:=if a:i=p then by rw[a];simpa[rtU (m:=0) le_rfl,jB]using cA (·.jk) u0
 else if b:i=p+2 then by simpa[b,rtU (m:=2) (by omega)]using h2
 else z9 cl (by omega) hw
lemma f2:let B:=O.qD;let _S:=O.qH;let R:=Q.R;let _D:=Q.D;let F:=Q.qA;let K:=Q.qB;let P:=Y.P;let L:=jN Q;let M:=js Q;let V:=Qo Q;let X:=jF Q;let T:=qI Q;let z_:=v6 O Q;let z:=z0 hn;let p0:=Z p;let p1:=Z (p+1)
 (∀{y:G->Fin n}{K0:Set G}{P0:G->Prop},(∀i,p<=i->Z i∈K0)->(∀g,¬qaV Q Z p g->x g=y g)->(∀u,u∉K0->(F y u↔ F r u))->(∀u,u∉K0->F r u->K y u=K r u)->(∀u,u∉K0->F r u->M x u=M y u)->(∀u w,u∈K0->L x u w->∃i,p<=i/\u=Z i)->(∀u w,L y u w->F r u/\u∉K0)->(∀i w,p<=i->V x (Z i) w->∀g,(g∈B (Z i) R\/g∈B w R)->¬qaV Q Z p g->P0 g)->∀{g},¬qaV Q Z p g->¬P0 g->P x g=P y g)/\
 (∀{y:G->Fin n}{E:Set G},let K1:Set G:={u|(∃i,p<=i/\u=Z i)\/u∈E};let t:=T x Z p;QE Q Z p x->t 0=z_->t (-1)=z_->(t 1).jk=some (p1⁻¹*p0)->(t 1).jx=false->(t 1).vy=M r p1->(t 2).jk=none->(∀v w',F r v->L x v w'->¬X p1 p0 v w')->(∀g,¬qaV Q Z p g->x g=y g)->(∀u,u∉K1->(F y u↔ F r u))->(∀u,u∉K1->F r u->K y u=K r u)->(∀u,u∉K1->F r u->(∀i,p<=i->i≠ p+1->i< p+Q.W->(K x (Z i)).upper.jk=none)->M x u=M y u)->(∀u w,u∈K1->L x u w->∃i,p<=i/\u=Z i)->(∀u w,L y u w->F r u/\u∉K1)->(∀g∈B p0 R,P y g=z)->Qm d Z (p+1)/\qaD Q (P x) Z (p+1)/\(∀g,¬qaV Q Z (p+1) g->P x g=P y g)/\T (P x) Z (p+1) 0={t 1 with jx:=true}/\(∀m,1<=m->T (P x) Z (p+1) m=t (m+1))/\(∀m,m<=-1->T (P x) Z (p+1) m=t (m-1))):=by
 intro B S R D F K P L M V X T z_ z p0 p1;let Δ:=d9 O;let C:=cm O;let mp:=jo Q;let ma:=qQ Q;let U:=Y.Qu;refine(fun pab=>⟨pab,?_⟩) ?_
 {intro y K0 P0 hK ho hf hd hk hx hy ht g gK gP
  have:=c0 Q;have fb:∀u,u∉K0->(F x u↔ F y u):=fun u hu=>⟨fun h=>(hf u hu).2 (((z3 s u).1 h).resolve_right fun⟨i,hi,e⟩=>hu (e▸hK i hi)),fun h=>(z3 s u).2 (Or.inl ((hf u hu).1 h))⟩
  have dc:∀u,u∉K0->F y u->K x u=K y u:=fun _ u h=>let k:=(hf _ u).1 h;(z4 s k).trans (hd _ u k).symm
  have A:∀u w,u∉K0->F y u->S u w<=D->∀a,(a∈B u (42*R)\/a∈B w (42*R))->¬qaV Q Z p a:=fun u w hu h d0 a ha ⟨i,hi,ai⟩=>by{have:=s.sep u ((hf u hu).1 h) i hi;exact ha.elim (nb (by omega) ai) (t0 (v:=u) (by dsimp[S]at d0;omega) ai)}
  have pr:∀u w,u∉K0->(L x u w↔ L y u w):=fun u w hu=>by{have m:=q3 (fb u hu) (dc u hu);dsimp[L];by_cases h:F y u;{simp[jN,show jo Q x u=jo Q y u from m,show js Q x u=js Q y u from hk u hu ((hf u hu).1 h)]};simp[jN,show jo Q x u=jo Q y u from m,pn h]};have sr:∀u w,u∉K0->F y u->(L x u w\/L y u w)->(V x u w↔ V y u w):=fun u w hu h pe=>by{
  have U:=pr u w hu;have d0:=md (pe.elim U.1 id);obtain⟨he,hc,ma'⟩:=e5 d0 fun _ a=>ho _ (A u w hu h d0.2 _ (a.imp b4 b4));have H:∀q,((21*R< S q u/\21*R< S q w)->∀t:G->Fin n,mp (ma t u w) q=mp t q)/\(¬(21*R< S q u/\21*R< S q w)->mp (ma x u w) q=mp (ma y u w) q/\mp x q=mp y q):=fun q=>
  ⟨fun f t=>q2 fun a ha=>e4 (nb (by dsimp[S]at f;have:=C q u;omega) ha) (nb (by dsimp[S]at f;have:=C q w;omega) ha),fun f=>by have xz:∀a∈B q (20*R),x a=y a:=fun a ha=>ho a (A u w hu h d0.2 a (by have:=mb.1 ha;by_cases h1:S q u<=21*R;{exact Or.inl (mb.2 (by dsimp[S]at h1;have:=Δ u q a;have:=C u q;omega))};exact Or.inr (mb.2 (by dsimp[S]at f h1;have:=Δ w q a;have:=C w q;omega))));exact⟨q2 fun a ha=>if hm:a∈B u R\/a∈B w R then ma' a hm else by dsimp[ma];rw[e4 (mt Or.inl hm) (mt Or.inr hm),e4 (mt Or.inl hm) (mt Or.inr hm),xz a ha],q2 xz⟩⟩
  exact⟨fun⟨a,b,c,e⟩=>⟨U.1 a,b.imp he.1 hc.1,fun u' w' ne f=>if k:u'∈K0 then((hy u' w' f).2 k).elim else c u' w' ne ((pr u' w' k).2 f),fun q=>if f:21*R< S q u/\21*R< S q w then(H q).1 f y else let ⟨r1,r2⟩:=(H q).2 f;by dsimp[mp]at r1 r2;rw[<-r1,<-r2];exact e q⟩,fun⟨a,b,c,e⟩=>⟨U.2 a,b.imp he.2 hc.2,fun u' w' ne f=>if k:u'∈K0 then by{obtain⟨i,hi,q⟩:=hx u' w' k f;have d':=(md f).2;subst q;exact z8 s ((hf u hu).1 h) hi d0.2 d'}else c u' w' ne ((pr u' w' k).1 f),fun q=>if f:21*R< S q u/\21*R< S q w then(H q).1 f x else let ⟨r1,r2⟩:=(H q).2 f;by dsimp[mp]at r1 r2;rw[r1,r2];exact e q⟩⟩}
  by_cases ex:∃u w,V y u w/\(g∈B u R\/g∈B w R)
  {obtain⟨u,w,o,hm⟩:=ex;have hu:=(hy u w o.1).2;have h:=mf o.1;have d0:=md o.1;dsimp[P];rw[Y.Qq x u w ((sr u w hu h (Or.inr o.1)).2 o) g hm,Y.Qq y u w o g hm];exact(e5 d0 fun _ a=>ho _ (A u w hu h d0.2 _ (a.imp b4 b4))).2.2 g hm}
  {dsimp[P];rw[U y g fun u w h m=>ex ⟨u,w,h,m⟩,U x g fun u w sx hm=>if k:u∈K0 then let ⟨i,hi,e⟩:=hx u w k sx.1;gP (ht i w hi (e▸sx) g (e▸hm) gK)else ex ⟨u,w,(sr u w k ((fb u k).1 (mf sx.1)) (Or.inl sx.1)).1 sx,hm⟩,ho g gK]}}
 {intro y E K1 t A u0 l0 m1 s1 g1 h2 rn ho hf hd0 hk hx hy hrm
  have:=c0 Q;have hd:D/2<=S p1 p0/\S p1 p0<=D:=by{dsimp[S];rw[C];exact⟨s.ch.step_lo p le_rfl,s.ch.step_hi p le_rfl⟩};have dp:D/2<=S 1 (p1⁻¹*p0)/\S 1 (p1⁻¹*p0)<=D:=by{dsimp[S];rwa[di]};have d0:(K x p0).upper=z_/\(K x p0).lower=z_:=⟨by simpa[t,T,rtU (m:=0) le_rfl]using u0,by simpa[t,T,rtL (m:=-1) (by omega)]using l0⟩
  have I:∀i,p<=i->i≠ p+1->i< p+Q.W->(K x (Z i)).upper.jk=none:=fun i hi ne hw=>e9 A u0 h2 hi ne hw;dsimp[t,T]at m1 s1 g1;rw[rtU (m:=1) (by omega)]at m1 s1 g1
  let J:=s.onCh.2;have mp0:mp x p1=some ⟨(K x p1).upper.v7,(K x p1).upper.vy,p1⁻¹*p0⟩:=by dsimp[mp];rw[pf (J.1 _ (by omega)),m1];dsimp[K,p1,p0,D,S]at dp ⊢;simp[dp]
  have bp:d.bus p1<=d.bus p0+10*Q.J:=by have:=s.ch.step_hi p le_rfl;have:=d.vO p1 p0;have:=C p1 p0;dsimp[p1,p0]at *;omega
  have k1:=k0 s (u:=p1) fun i hi hb ne=>by{have hw:i< p+Q.W:=by{by_contra h;push Not at h;have:=z6 s.ch h bp;have:=mb.1 hb;omega};rw[pf (J.1 i hi),I i hi (fun e=>ne (cA Z e)) hw];simp};have m2:∀g∈B p0 (22*R),g∉B p0 R->x g=z:=fun g hg ho=>by rw[s.agr g fun⟨i,hi,gi⟩=>if e:i=p then by dsimp[p0]at ho;subst e;exact ho gi else nb (by have:=q7 s.ch le_rfl hi (Ne.symm e);dsimp[p0,R]at *;omega) gi hg];exact s.miss p le_rfl g hg
  have pa:L x p1 p0:=⟨_,mp0,by group,by rw[k1,g1]⟩
  have l:qZ Q x p1 p0:=⟨J.1 _ (by omega),by rw[J.2.1 _ (by omega)];simp[show p+1≠ p by omega],by rw[J.2.2.2 _ (by omega)];simp[show p+1≠ p by omega,p1,p0],s1,J.1 p le_rfl,by rw[J.2.1 p le_rfl];simp,J.2.2.1 p le_rfl,by rw[J.2.2.2 p le_rfl];simp,d0.1,d0.2,fun g hg ho=>m2 g (j1 hg) ho⟩
  have n0:∀w,¬L x p0 w:=fun w ⟨_,hf,_,_⟩=>by rw[pf (J.1 p le_rfl),I p le_rfl (by omega) (by rw[Q.hW];omega)]at hf;simp at hf
  have nc:∀v w',v≠ p1->L x v w'->¬X p1 p0 v w':=fun v w' ne hf=>by{rcases (z3 s v).1 (mf hf) with hr|⟨i,hi,rfl⟩;{exact rn v w' hr hf};have hw:p+Q.W<=i:=by{by_contra h;obtain⟨_,hm,_,_⟩:=hf;rw[pf (J.1 i hi),I i hi (fun e=>ne (cA Z e)) (by omega)]at hm;simp at hm};exact e8 s hi hw hd.2 hd.2 (md hf).2};obtain⟨fr,nr⟩:=Y.VL pa l nc m2;have f1:=f3 hd.1 l.1 ((qV Q x _ l.1).jI) fr nr fun g gi=>by simp[qQ,if_neg (fun h=>ec h l),l];exact dh _ _ _ (qd4 (by dsimp[D,S]at hd;omega) gi)
  have N:∀i,p+2<=i->F (P x) (Z i)/\Q.qB (P x) (Z i)=Q.qB x (Z i):=fun i hi=>k2 s (by omega) fun j w hj sj g hg=>
  if a:j=p+1 then by subst a;rw[mu sj.1 pa];exact⟨nb (by have:=q7 s.ch (i:=p+1) (j:=i) (by omega) (by omega) (by omega);dsimp[p1,R,D]at *;omega) hg,nb (by have:=q7 s.ch (i:=p) (j:=i) le_rfl (by omega) (by omega);dsimp[p0,R,D]at *;omega) hg⟩
  else if b:j=p then(n0 w (by dsimp[p0];exact b▸sj.1)).elim else(z7 s (by omega) w sj).elim
  have ch':Qm d Z (p+1):=⟨fun _ h=>s.ch.step_lo _ (by omega),fun _ h=>s.ch.step_hi _ (by omega),fun _ h=>s.ch.h_step _ (by omega)⟩
  refine⟨ch',i0 ch' (fun i hi=>if a:i=p+1 then a▸f1.1 else(N i (by omega)).1)
  (fun i hi=>by by_cases a:i=p+1;{subst a;simp[P,f1.2,Qd.jI,J.2.2.1 (p+1) (by omega),p1]};rw[(N i (by omega)).2];exact⟨by rw[J.2.1 i (by omega)];simp[show i≠ p by omega,a],J.2.2.1 i (by omega),by rw[J.2.2.2 i (by omega)];simp[show i≠ p by omega,a]⟩),fun g ge=>if g0:g∈B p0 R then by change Y.P x g=P y g;rw[fr g (Or.inr g0),hrm g g0];simp[qQ,if_neg (fun h=>ec h l),l,dB Q _ _ _ g0,z,z0]
  else pab (K0:=K1) (P0:=(·∈B p0 R)) (fun i hi=>Or.inl ⟨i,hi,rfl⟩) ho hf hd0 (fun u hu hr=>hk u hu hr I) hx hy (fun i w hi s' g' hg' ng=>if a:i=p+1 then by subst a;exact hg'.elim (fun h=>(ng ⟨p+1,by omega,h⟩).elim) fun h=>by rwa[mu s'.1 pa]at h else if b:i=p then(n0 w (by dsimp[p0];exact b▸s'.1)).elim else(z7 s (by omega) w s').elim)
  (fun⟨i,hi,gi⟩=>if a:i=p then g0 (by subst a;exact gi)else ge ⟨i,by omega,gi⟩) g0,by dsimp[T,t];rw[rtU (m:=0) le_rfl,add_zero,f1.2,rtU (m:=1) (by omega)];rfl,fun m hm=>by dsimp[T,t];rw[rtU (by omega),rtU (by omega),(N (p+1+m) (by omega)).2,show p+(m+1)=p+1+m by omega],fun m hm=>by dsimp[T,t];rw[rtL (by omega),rtL (by omega),show p+1+(-1-m)=p+(-1-(m-1)) by omega];by_cases a:m=-1;{subst a;simp[P,f1.2,Qd.jI,p1]};rw[(N (p+(-1-(m-1))) (by omega)).2]⟩}
end S2
lemma Qj.qeP {i:ℤ}{c:Fin Q.C}{u:G}(hs:Qj d r Z p x)(hi:p<=i)(hu:Q.qY x u c)(hd:O.qH (Z i) u<=21*Q.R):u=vt Q (Z i) c:=by
 have:=c0 Q;by_cases h:O.qH (Z i) u<=Q.R+Q.r;{exact Q.qag x (Z i) u c (hs.onCh.2.1 i hi) hu (mb.2 h)};exfalso;obtain⟨q,g,e⟩:=qap Q hu;have:=mb.1 g;have T:=d9 O;have f:¬qaV Q Z p q:=by rintro⟨j,hj,qj⟩;have:=mb.1 qj;by_cases a:j=i;{subst a;have:=T (Z j) q u;have:=cm O u q;omega};have:=q7 hs.ch hj hi a;have:=T (Z j) q u;have:=T (Z j) u (Z i);have:=cm O u (Z i);have:=cm O u q;omega
 exact e (by rw[hs.agr q f];exact hs.miss i hi q (mb.2 (by have:=T (Z i) u q;omega)))
noncomputable def qaA (r:G->Fin n)(Z:ℤ->G)(p:ℤ)(tape:ℤ->Vc O Q):G->Fin n:=fun g=>if h:∃i,p<=i/\g∈O.qD (Z i) Q.R then q9 Z p h.choose (tape (h.choose-p)) (tape (-1-(h.choose-p))) g else r g
lemma qbu {t:ℤ->Vc O Q}(A:Qm d Z p)(C:Qb hn r) (E:∀m,RecOk (code:=Q) (t m)) (F:∀i,p<=i->∀g∈O.qD (Z i) (22*Q.R),r g=z0 hn)(G:∀v,Q.qA r v->∀i,p<=i->50*Q.D< O.qH v (Z i)):Qj d r Z p (qaA r Z p t)/\∀m,qI Q (qaA r Z p t) Z p m=t m:=by
 let B:=O.qD;let R:=Q.R;let a:=qaA r Z p t;have:=c0 Q;have h:∀i,p<=i->∀g∈B (Z i) (20*R),a g=q9 Z p i (t (i-p)) (t (-1-(i-p))) g:=fun i hi g hg=>by
  by_cases e:g∈B (Z i) R
  {have f:∃j,p<=j/\g∈B (Z j) R:=⟨i,hi,e⟩;dsimp[a,qaA];rw[dif_pos f];exact cA (fun j=>q9 Z p j (t (j-p)) (t (-1-(j-p))) g) (by_contra fun ne=>nb (by have:=q7 A f.choose_spec.1 hi ne;omega) e f.choose_spec.2)}
  {have k:¬∃j,p<=j/\g∈B (Z j) R:=fun⟨j,hj,gj⟩=>if ji:j=i then e (ji▸gj)else nb (by have:=q7 A hj hi ji;omega) hg gj;dsimp[a,qaA];rw[dif_neg k,(z2 A hi (E _) (E _)).1 g e];exact F i hi g (j1 hg)}
 have c:∀i,p<=i->Q.qA a (Z i)/\Q.qB a (Z i)=⟨decide (i=p),some ((Z i)⁻¹*Z (i+1)),if i=p then none else some ((Z i)⁻¹*Z (i-1)),t (i-p),t (-1-(i-p))⟩:=fun i hi=>by{obtain⟨_,l,n⟩:=z2 A hi (E _) (E _);exact⟨(fl _ _ _ (h i hi)).2 l,by rw[dl _ _ _ fun g hg=>h i hi g (j0 hg),n]⟩}
 refine⟨⟨A,i0 A (fun _ h=>(c _ h).1) fun _ h=>by rw[(c _ h).2];simp,C,fun g h=>by dsimp[a,qaA];rw[dif_neg (show¬∃i,p<=i/\g∈O.qD (Z i) Q.R from h)],F,G⟩,fun m=>?_⟩
 by_cases o:0<=m;{rw[rtU o,(c (p+m) (by omega)).2];exact cA t (by omega)};rw[rtL (by omega),(c (p+(-1-m)) (by omega)).2];exact cA t (by omega)
lemma Qj.qbG (hs:Qj d r Z p x):Qj d (d.QA r) Z p (d.QA x)/\∀m,qI Q (d.QA x) Z p m=qI Q x Z p (m+d.qM):=by
 let F:=Q.qA;let o0:=hs.onCh.2;have:=c0 Q;have a:=z3 hs;let K:Set G:={v|∀i,p<=i->v≠ Z i};have c:∀g,(∀v,(F x v\/F r v)->v∉K->g∉O.qD v Q.R)↔¬qaV Q Z p g:=fun g=>
 ⟨fun h ⟨i,hi,gi⟩=>h (Z i) (Or.inl (o0.1 i hi)) (fun n=>n i hi rfl) gi,fun h v hv j gv=>let ⟨i,hi,e⟩:∃i,p<=i/\v=Z i:=hv.elim (fun hx=>((a v).1 hx).elim (fun hr=>(j fun i hi e=>z5 hs hi (e▸hr)).elim) id) (fun hr=>(j fun i hi e=>z5 hs hi (e▸hr)).elim);h ⟨i,hi,e▸gv⟩⟩
 refine⟨⟨hs.ch,⟨hs.onCh.1,fun i hi=>(d.Vs _ _).2 (o0.1 i hi),fun i hi=>by rw[(d.Vf _ _ (o0.1 i hi)).1];exact o0.2.1 i hi,fun i hi=>by rw[(d.Vf _ _ (o0.1 i hi)).2.1];exact o0.2.2.1 i hi,fun i hi=>by rw[(d.Vf _ _ (o0.1 i hi)).2.2];exact o0.2.2.2 i hi⟩,(d.VF r hs.fin).1,fun g h=>d.Qae x r K (fun k o=>hs.agr k ((c k).1 o)) (fun v w hv q s l=>by{have f:=hv.elim (fun hx=>((a v).1 hx).elim id fun⟨i,hi,e⟩=>(s i hi e).elim) id;have⟨i,hi,e⟩:∃i,p<=i/\w=Z i:=q.elim (fun hx=>((a w).1 hx).elim (fun hr=>(l fun i hi e=>z5 hs hi (e▸hr)).elim) id) (fun hr=>(l fun i hi e=>z5 hs hi (e▸hr)).elim);have:=hs.sep v f i hi;rw[e];omega}) g ((c g).2 h),fun _ h _ a=>(d.Vo r _ fun v hv gv=>nb (by have:=hs.sep v hv _ h;omega) a gv).trans (hs.miss _ h _ a),fun v h _ k=>hs.sep v ((d.Vs r v).1 h) _ k⟩,fun m=>d.Qaa x Z p m hs.onCh⟩
lemma Qj.qbH (hs:Qj d r Z p x)(A:QE Q Z p x)(B:∀v,Q.qA r v->d.bus v<=d.bus (Z p)+10*Q.J)(_:∀v w,Q.qA r v->O.qH v w<=Q.D->∀i,p<=i->50*Q.D< O.qH w (Z i))(C:∀v,Q.qA (Y.P r) v->∀i,p<=i->50*Q.D< O.qH v (Z i))(E:(qI Q x Z p 0).jk=none)(F:(qI Q x Z p 1).jk=none):Qj d (Y.P r) Z p (Y.P x)/\∀m,qI Q (Y.P x) Z p m=qI Q x Z p m:=by
 have:=c0 Q;let G:=hs.onCh.2;have h:∀i,p<=i->i< p+Q.W->(Q.qB x (Z i)).upper.jk=none:=fun i hi hw=>if a:i=p then by subst a;rwa[rtU (m:=0) le_rfl,add_zero]at E else if b:i=p+1 then by subst b;rwa[rtU (m:=1) (by omega)]at F else z9 A (by omega) hw
 have f:∀i,p<=i->i< p+Q.W->∀w,¬jN Q x (Z i) w:=fun i hi hw _ ⟨_,hf,_,_⟩=>by rw[pf (G.1 i hi),h i hi hw]at hf;simp at hf
 have c:∀i,p<=i->Q.qA (Y.P x) (Z i)/\Q.qB (Y.P x) (Z i)=Q.qB x (Z i):=fun i hi=>k2 hs hi fun j w q n=>if hw:j< p+Q.W then(f j q hw w n.1).elim else(z7 hs (by omega) w n).elim
 have l:∀g,¬qaV Q Z p g->Y.P x g=Y.P r g:=fun g s=>(f2 hs).1 (K0:={u|∃i,p<=i/\u=Z i}) (P0:=fun _=>False) (fun i h=>⟨i,h,rfl⟩) hs.agr (fun _ _=>Iff.rfl) (fun _ _ _=>rfl) (fun u _ hr=>e7 hs B hr fun i hi hw _=>by rw[pf (G.1 i hi),h i hi hw];simp) (fun _ _ hk _=>hk) (fun u _ hf=>⟨mf hf,fun⟨i,hi,e⟩=>z5 hs hi (e▸mf hf)⟩) (fun i w hi o=>if hw:i< p+Q.W then(f i hi hw w o.1).elim else(z7 hs (by omega) w o).elim) s id
 refine⟨⟨hs.ch,i0 hs.ch (fun _ h=>(c _ h).1) fun i hi=>by rw[(c i hi).2];exact⟨G.2.1 i hi,G.2.2.1 i hi,G.2.2.2 i hi⟩,(Y.Qr r hs.fin).1,l,p2 hs,C⟩,fun m=>?_⟩
 by_cases k:0<=m;{rw[rtU k,rtU k,(c (p+m) (by omega)).2]};rw[rtL (by omega),rtL (by omega),(c (p+(-1-m)) (by omega)).2]
lemma Qj.qd0 (M:Qm d Z p)(hs:Qj d r Z (p+1) x)(a2:QE Q Z (p+1) x)(a3:∀v,Q.qA r v->d.bus v<=d.bus (Z p)+10*Q.J)(a4:∀v w,Q.qA r v->O.qH v w<=Q.D->∀i,p<=i->50*Q.D< O.qH w (Z i))(a5:∀v,Q.qA (Y.P r) v->∀i,p<=i->50*Q.D< O.qH v (Z i))(a6:∀g∈O.qD (Z p) (22*Q.R),r g=z0 hn)(a7:(qI Q x Z (p+1) 1).jk=none)(a8:(qI Q x Z (p+1) 0).jk=some ((Z (p+1))⁻¹*Z p))(a9:(qI Q x Z (p+1) 0).jx=true)(b1:(qI Q x Z (p+1) 0).v7=0)(b2:(qI Q x Z (p+1) 0).vy=js Q r (Z (p+1))):Qj d (Y.P r) Z p (Y.P x)/\qI Q (Y.P x) Z p 0=v6 O Q/\qI Q (Y.P x) Z p (-1)=v6 O Q/\qI Q (Y.P x) Z p 1={qI Q x Z (p+1) 0 with jx:=false}/\(∀m,2<=m->qI Q (Y.P x) Z p m=qI Q x Z (p+1) (m-1))/\(∀m,m<=-2->qI Q (Y.P x) Z p m=qI Q x Z (p+1) (m+1)):=by
 let B:=O.qD;let S:=O.qH;let R:=Q.R;let D:=Q.D;let F:=Q.qA;let K:=Q.qB;let P:=Y.P;let q_:=jN Q;let c:=Z p;let f:=Z (p+1);have:=c0 Q;let L:=hs.onCh.2;let C:=cm O;have hd:D/2<=S f c/\S f c<=D:=by{dsimp[S];rw[cm O];exact⟨M.step_lo p le_rfl,M.step_hi p le_rfl⟩};have E:D/2<=S 1 (f⁻¹*c)/\S 1 (f⁻¹*c)<=D:=by{dsimp[S];rwa[di]};have V:∀v,F r v->d.bus v<=d.bus f+10*Q.J:=fun _ h=>by dsimp[f];have:=a3 _ h;have:=M.h_step p le_rfl;omega
 have A:∀g∈B c (22*R),x g=z0 hn:=fun g h=>(hs.agr g fun⟨i,hi,e⟩=>nb (by have:=q7 M le_rfl (j:=i) (by omega) (by omega);dsimp[c,R];omega) e h).trans (a6 g h)
 rw[rtU (m:=0) le_rfl,add_zero]at a8 a9 b1 b2;rw[rtU (m:=1) (by omega)]at a7
 have s:(K x (Z (p+2))).upper.jk=none:=by rwa[add_assoc]at a7
 have X:=k0 hs (u:=f) fun i hi hb ne=>by{have hw:i< p+1+Q.W:=by{by_contra h;push Not at h;have:=z6 hs.ch h (by linarith:d.bus f<=d.bus f+10*Q.J);have:=mb.1 hb;omega};rw[pf (L.1 i hi)];by_cases a:i=p+2;{subst a;dsimp[K]at s;simp[s]};rw[z9 a2 (by have:i≠ p+1:=fun e=>ne (cA Z e);omega) hw];simp}
 have y:q_ x f c:=⟨⟨0,(K x f).upper.vy,f⁻¹*c⟩,by rw[pf (L.1 _ le_rfl),a8];dsimp[K,f,c,D,S]at E ⊢;simp[E,b1],by simp,by rw[X,b2]⟩
 have k:qU Q x f c:=⟨L.1 _ le_rfl,by rw[L.2.1 _ le_rfl];simp,by rw[L.2.2.2 _ le_rfl];simp,a9,fun _ h=>A _ (j1 h)⟩
 have U:∀z_ w',z_≠ f->q_ x z_ w'->¬jF Q f c z_ w':=fun z_ w' ne hf=>by{have d':=(md hf).2;rcases (z3 hs z_).1 (mf hf) with hr|⟨i,hi,rfl⟩;{exact fun m=>z8 hs hr le_rfl d' hd.2 (n1 m)};have hw:p+1+Q.W<=i:=by{by_contra l;push Not at l;obtain⟨_,hm,_,_⟩:=hf;rw[pf (L.1 i hi)]at hm;by_cases a:i=p+2;{subst a;rw[s]at hm;simp at hm};rw[z9 a2 (by have:i≠ p+1:=fun e=>ne (cA Z e);omega) l]at hm;simp at hm};exact e8 hs hi hw hd.2 (by rw[O.vf];omega) d'}
 obtain⟨N,I⟩:=Y.VQ y k U A;have q:=f3 hd.1 k.1 ((qV Q x _ k.1).jR E) N I fun g gi=>by simp[qQ,k];exact io _ _ _ _ (qd4 (by dsimp[S]at hd;omega) gi)
 have t:F (P x) c/\K (P x) c=vU G (KM O Q) n hn Q.C (some (c⁻¹*f)):=by{let H:=Q.qT x f ((K x f).jR (f⁻¹*c));have L:R+20*R< S f c:=by{dsimp[R,D,S]at hd ⊢;omega};have T:=ib H c (c⁻¹*f) (fun _ h=>by dsimp[H];rw[wo _ _ _ _ (nb L h)];exact A _ (j1 h)) (by rw[di];exact M.step_lo p le_rfl) (by rw[di];exact M.step_hi p le_rfl);have ag:∀g∈B c (20*R),P x g=Q.qX H c (c⁻¹*f) g:=fun g hg=>if gi:g∈B c R then by{dsimp[P,H,K];rw[N g (Or.inr gi)];simp[qQ,k]}else by{dsimp[P];rw[I g (fun h=>h.elim (nb (by dsimp[R,D,S]at hd ⊢;omega) hg) gi) (Or.inr (by have:=mb.1 hg;have:=C c g;omega)),io _ _ _ _ gi];dsimp[H];rw[wo _ _ _ _ (nb L hg)]};exact⟨(fl _ _ _ ag).2 T.1,by dsimp[K];rw[dl _ _ _ fun _ h=>ag _ (j0 h)];exact T.2⟩}
 have o:∀i,p+2<=i->F (P x) (Z i)/\K (P x) (Z i)=K x (Z i):=fun i hi=>k2 hs (by omega) fun j w hj sj g hg=>
 if a:j=p+1 then by subst a;rw[mu sj.1 y];exact⟨nb (by have:=q7 M (i:=p+1) (j:=i) (by omega) (by omega) (by omega);dsimp[f,R,D]at *;omega) hg,nb (by have:=q7 M (i:=p) (j:=i) le_rfl (by omega) (by omega);dsimp[c,R,D]at *;omega) hg⟩
 else if b:j=p+2 then by subst b;obtain⟨_,hm,_,_⟩:=sj.1;rw[pf (L.1 (p+2) (by omega))]at hm;dsimp[K]at s;simp[s]at hm else(z7 hs (by omega) w sj).elim
 have ag:∀g,¬qaV Q Z p g->P x g=P r g:=fun g ge=>(f2 hs).1 (K0:={u|∃i,p+1<=i/\u=Z i}) (P0:=(·∈B c R)) (fun i h=>⟨i,h,rfl⟩) hs.agr (fun _ _=>Iff.rfl) (fun _ _ _=>rfl) (fun u _ hr=>e7 hs V hr fun i hi hw _=>by rw[pf (L.1 i hi)];by_cases a:i=p+1;{subst a;dsimp[f,c,D,S]at E;simp[a8,b1,E]};by_cases b:i=p+2;{rw[b];dsimp[K]at s;simp[s]};rw[z9 a2 (by omega) hw];simp)
  (fun _ _ hk _=>hk) (fun u _ hf=>⟨mf hf,fun⟨i,hi,e⟩=>z5 hs hi (e▸mf hf)⟩) (fun i w hi s' g' hg' ng=>by by_cases a:i=p+1;{subst a;exact hg'.elim (fun h=>(ng ⟨p+1,le_rfl,h⟩).elim) fun h=>by rwa[mu s'.1 y]at h};by_cases b:i=p+2;{obtain⟨_,hm,_,_⟩:=s'.1;rw[b,pf (L.1 (p+2) (by omega)),s]at hm;simp at hm};exact(z7 hs (by omega) w s').elim)
  (fun⟨i,hi,gi⟩=>ge ⟨i,by omega,gi⟩) (fun h=>ge ⟨p,le_rfl,h⟩)
 have m':∀i,p<=i->∀g∈B (Z i) (22*R),P r g=z0 hn:=fun i hi g gi=>by{dsimp[P];rw[Y.Qu r g fun v w sv hm=>by{have hv:=mf sv.1;have y_:=(md sv.1).2;have dv:50*D< S v (Z i)+D:=if a:i=p then by{rw[a];have:=hs.sep v hv (p+1) le_rfl;have:=d9 O v c f;have:=M.step_hi p le_rfl;have:=C c f;dsimp[c,f,D,S]at *;omega}else by{have:=hs.sep v hv i (by omega);dsimp[D,S]at *;omega};dsimp[D,S]at dv;exact hm.elim (nb (by dsimp[R,D]at *;omega) gi) (nb (by have:=a4 v w hv y_ i hi;dsimp[R,D]at *;omega) gi)}];exact if a:i=p then a6 g (a▸gi)else hs.miss i (by omega) g gi}
 dsimp[F,K,P,c,f]at o q t;refine⟨⟨M,i0 M (fun i hi=>if a:i=p then a▸t.1 else if b:i=p+1 then b▸q.1 else(o i (by omega)).1)
 (fun i hi=>by by_cases a:i=p;{subst a;simp[t.2,vU]};by_cases b:i=p+1;{subst b;simp[q.2,Qd.jR,show p+1≠ p by omega,L.2.2.1 _ le_rfl]};rw[(o i (by omega)).2];exact⟨by rw[L.2.1 i (by omega)];simp[b,a],L.2.2.1 i (by omega),by rw[L.2.2.2 i (by omega)];simp[b,a]⟩),(Y.Qr r hs.fin).1,ag,m',a5⟩,by simp[rtU (m:=0) le_rfl,t.2,vU,v6],by simp[rtL (m:=-1) (by omega),t.2,vU,v6],by rw[rtU (m:=1) (by omega),rtU (m:=0) le_rfl,add_zero,q.2,Qd.jR],fun m h=>by rw[rtU (by omega),rtU (by omega),(o (p+m) (by omega)).2,show p+1+(m-1)=p+m by omega],fun m hm=>by rw[rtL (by omega),rtL (by omega),show p+1+(-1-(m+1))=p+(-1-m) by omega];by_cases a:m=-2;{subst a;simp[q.2,Qd.jR]};exact cA Qd.lower (o (p+(-1-m)) (by omega)).2⟩
noncomputable def qaY (r:G->Fin n)(v:G):Fin (KM O Q):=(qa7 O Q.J ((O.qD v Q.J).filter fun w=>w≠ v/\(jo Q r w).isSome) v (Finset.filter_subset _ _) fun w=>((jo Q r w).map (·.guess)).getD 0-js Q r w).choose
lemma z1 {r:G->Fin n}{v w:G}(hw:w∈O.qD v Q.J)(ne:w≠ v){m:Vt G (KM O Q)}(hp:jo Q r w=some m):qaY r v≠ m.guess-js Q r w:=by simpa[qaY,hp]using (qa7 O Q.J ((O.qD v Q.J).filter fun w=>w≠ v/\(jo Q r w).isSome) v (Finset.filter_subset _ _) fun w=>((jo Q r w).map (·.guess)).getD 0-js Q r w).choose_spec w (Finset.mem_filter.2 ⟨hw,ne,by simp[hp]⟩)
lemma Qj.qbT (hs:Qj d r Z p x)(A:QE Q Z p x)(B:∀v,Q.qA r v->d.bus v<=d.bus (Z p)+10*Q.J)(_:∀v w,Q.qA r v->O.qH v w<=Q.D->∀i,p<=i->50*Q.D< O.qH w (Z i))(C:∀v,Q.qA (Y.P r) v->∀i,p+1<=i->50*Q.D< O.qH v (Z i))(F:qI Q x Z p 0=v6 O Q)(G:qI Q x Z p (-1)=v6 O Q)(H:(qI Q x Z p 1).jk=some ((Z (p+1))⁻¹*Z p))(I:(qI Q x Z p 1).jx=false)(K:(qI Q x Z p 1).v7=0)(L:(qI Q x Z p 1).vy=js Q r (Z (p+1)))(M:(qI Q x Z p 2).jk=none):Qj d (Y.P r) Z (p+1) (Y.P x)/\qI Q (Y.P x) Z (p+1) 0={qI Q x Z p 1 with jx:=true}/\(∀m,1<=m->qI Q (Y.P x) Z (p+1) m=qI Q x Z p (m+1))/\(∀m,m<=-1->qI Q (Y.P x) Z (p+1) m=qI Q x Z p (m-1)):=by
 have:=c0 Q;have q:O.qH (Z (p+1)) (Z p)<=Q.D:=cm O (Z p) (Z (p+1))▸hs.ch.step_hi p le_rfl;obtain⟨o,c,n,k,j,f⟩:=(f2 hs).2 (E:=∅) A F G H I L M (fun v' w' hr hf s=>z8 hs hr (by omega) (md hf).2 q (n1 s)) hs.agr (fun _ _=>Iff.rfl) (fun _ _ _=>rfl)
  (fun u _ hr mn=>e7 hs B hr fun i hi hw _=>by rw[pf (hs.onCh.2.1 i hi)];by_cases a:i=p+1;{rw[a];rw[rtU (m:=1) (by omega)]at H K;simp[H,K,di,cm O,hs.ch.step_lo p le_rfl,hs.ch.step_hi p le_rfl]};rw[mn i hi a hw];simp)
  (fun _ _ hk _=>hk.elim id False.elim) (fun u _ hf=>⟨mf hf,fun h=>h.elim (fun⟨i,hi,e⟩=>z5 hs hi (e▸mf hf)) id⟩) (fun _ t=>p2 hs p le_rfl _ (j2 t));exact⟨⟨o,c,(Y.Qr r hs.fin).1,n,fun _ h=>p2 hs _ (by omega),C⟩,k,j,f⟩
noncomputable abbrev r0 (r:G->Fin n)(v q:G):G->Fin n:=Q.qT (Q.qX r v q) v ⟨true,some q,none,{v6 O Q with jk:=some q,v7:=qaY r v,vy:=js Q r v+1},v6 O Q⟩
private noncomputable def qc0 (Y:Qg O Q)(r:G->Fin n)(Z:ℤ->G)(p:ℤ):G->Fin n:=let v:=Z (p+1);fun g=>if g∈O.qD v Q.R then z0 hn else Y.P (r0 (Q:=Q) r v (v⁻¹*Z p)) g
lemma Qj.qc6 {H:ℤ}(hs:Qj d r Z p x)(a1:QE Q Z p x)(a2:∀v,Q.qA r v->d.bus v<=H)(a3:H+80*Q.D<=d.bus (Z p))(a4:∀v,Q.qA r v->d.bus v<=d.bus (Z p)+10*Q.J)(_:∀v w,Q.qA r v->O.qH v w<=Q.D->∀i,p<=i->50*Q.D< O.qH w (Z i))(a5:qI Q x Z p 0=v6 O Q)(a6:qI Q x Z p (-1)=v6 O Q)(a7:(qI Q x Z p 1).jk=some ((Z (p+1))⁻¹*Z p))(a8:(qI Q x Z p 1).jx=false)(a9:(qI Q x Z p 1).v7=qaY r (Z (p+1)))(b1:(qI Q x Z p 1).vy=js Q r (Z (p+1)))(b2:(qI Q x Z p 2).jk=none):let vT:G->Fin n:=qc0 Y r Z p
 Qj d vT Z (p+1) (Y.P x)/\Qb hn vT/\qL hn vT=qL hn r/\qI Q (Y.P x) Z (p+1) 0={qI Q x Z p 1 with jx:=true}/\(∀m,1<=m->qI Q (Y.P x) Z (p+1) m=qI Q x Z p (m+1))/\(∀m,m<=-1->qI Q (Y.P x) Z (p+1) m=qI Q x Z p (m-1))/\(∀g,vT g≠ z0 hn->r g≠ z0 hn\/∃u,Q.qA vT u/\g∈O.qD u Q.R)/\(∀S:Finset G,(∀u∈S,Q.jE vT u/\¬Q.jE r u)->∃f:G->G,Set.InjOn f S/\∀u∈S,Q.qA r (f u)/\f u∉O.qD (Z (p+1)) Q.J/\O.qH (f u) u<=Q.D):=by
 let B:=O.qD;let S:=O.qH;let R:=Q.R;let D:=Q.D;let J:=Q.J;let F:=Q.qA;let K:=Q.qB;let P:=Y.P;let c:=js Q;let I:=jo Q;let d0:=v6 O Q;let z:=z0 hn;let p0:=Z p;let v:=Z (p+1);let q:=v⁻¹*p0;let U:=Y.Qu;let L:=Q.qaO;let q_:=jN Q;let bs:=d.vO;let C:=cm O;let H0:=Q.vM;have:=c0 Q;let o0:=hs.onCh.2;have hd:D/2<=S v p0/\S v p0<=D:=by{dsimp[S];rw[cm O];exact⟨hs.ch.step_lo p le_rfl,hs.ch.step_hi p le_rfl⟩};have j:D/2<=S 1 q:=by{dsimp[S];rw[di];exact hd.1};have k:S 1 q<=D:=by{dsimp[S];rw[di];exact hd.2};have fa:∀u w,u∉B v J->S u w<=D->¬jF Q v p0 u w:=fun u w N0 d'=>e3 (by have:=mt mb.2 N0;omega) hd.2 d'
 have bk:∀w,F r w->w∈B v J->∀w',¬q_ x w w':=fun w hw wb _ ⟨_,hf,_,mg⟩=>by{have ne:w≠ v:=fun e=>z5 (i:=p+1) hs (by omega) (by dsimp[v]at e;rwa[<-e]);have m0:=a7;rw[rtU (m:=1) (by omega)]at m0;have mp:I x v=some ⟨(K x v).upper.v7,(K x v).upper.vy,q⟩:=by{dsimp[I];rw[pf (o0.1 _ (by omega)),m0];dsimp[K,q,v,p0,S,D]at j k ⊢;simp[j,k]};have dq:=q4 (x:=x) (y:=r) (Finset.mem_erase.2 ⟨Ne.symm ne,mc.1 wb⟩) fun u hu un=>by{rw[Finset.mem_erase]at hu;by_cases o:∃i,p<=i/\u=Z i;{obtain⟨i,hi,rfl⟩:=o;have w0:i< p+Q.W:=by{by_contra h;push Not at h;have:=z6 hs.ch h (a4 w hw);have:=mb.1 hu.2;omega};rw[pf (o0.1 i hi),e9 a1 a5 b2 hi (fun e=>un (cA Z e)) w0,pn (z5 hs hi)]};exact q3 ⟨fun hx=>((z3 hs u).1 hx).elim id fun⟨i,hi,e⟩=>(o ⟨i,hi,e⟩).elim,fun hr=>(z3 hs u).2 (Or.inl hr)⟩ (z4 hs)};dsimp[I]at mp;rw[mp,pn (z5 (i:=p+1) hs (by omega))]at dq;have kq:c x w=c r w+(qI Q x Z p 1).v7:=by{rw[rtU (m:=1) (by omega)];simpa[add_comm]using dq};rw[pf ((z3 hs w).2 (Or.inl hw)),z4 hs hw,<-pf hw]at hf;dsimp[c]at kq;rw[kq,a9]at mg;exact z1 wb ne hf (eq_sub_of_add_eq' mg)};let mk:Fin (KM O Q):=qaY r v;let T:Vc O Q:={d0 with jk:=some q,v7:=mk,vy:=c r v+1};let s:V3 O Q:=⟨true,some q,none,T,d0⟩;let y:=r0 (Q:=Q) r v q;have y_:s.Valid O D Q.L:=⟨vs _ j k,vn _ _,vs _ j k,vI.1,vI.2,vI.2⟩;have A:=hs.miss (p+1) (by omega)
 have f0:=(ib r v q (fun _ h=>A _ (j1 h)) j k).1;have fv:=wf _ v s f0 y_;have dv:=wd _ v s f0 y_;have N:∀g,g∉B v R->y g=r g:=fun _ h=>(wo _ _ _ _ h).trans (io _ _ _ _ h);have fd:∀u,F y u↔ u=v\/F r u:=fun u=>if h:u=v then by rw[h];exact⟨fun _=>Or.inl rfl,fun _=>fv⟩ else by dsimp[F,y,r0];rw[Q.vk _ v s u f0 y_ h,H0 r v q u A j k h];simp[h]
 have dd:∀u,F r u->u≠ v->K y u=K r u:=fun u hu ne=>by dsimp[K,y,r0];rw[Q.va _ v s u f0 y_ ((H0 r v q u A j k ne).2 hu) ne,Q.vJ r v q u A j k hu ne]
 dsimp[F,K]at fd dd;have md':∀u,u≠ v->I y u=I r u:=fun u ne=>q3 (by rw[fd u];simp[ne]) (fun hr=>dd u hr ne)
 dsimp[I]at md'
 have V:∀u w,q_ y u w->F r u/\u∉B v J:=fun u w hp=>by{rcases (fd u).1 (mf hp) with rfl|hr;{obtain⟨_,hf,_,mg⟩:=hp;rw[pf fv,dv]at hf;simp[s,T]at hf;rcases hf with ⟨_,rfl⟩;have kv:c y v=c r v:=by{dsimp[c];rw[q1,q1];exact Finset.sum_congr rfl fun t h=>by rw[md' t (Finset.mem_erase.1 h).1]};dsimp[c]at kv;rw[kv]at mg;have:=O.qd6 (2*Q.J);have e:1=(0:Fin (KM O Q)):=add_left_cancel (a:=js Q r v) (by simpa[s,T,c]using mg.symm);simp[Fin.ext_iff,Nat.mod_eq_of_lt (show 1< KM O Q by dsimp[KM];omega)]at e};{refine⟨hr,fun wb=>?_⟩;have ne:u≠ v:=fun e=>z5 (i:=p+1) hs (by omega) (by dsimp[v]at e;rwa[<-e]);obtain⟨_,hf,_,mg⟩:=hp;rw[md' u ne]at hf;have dq:=q4 (x:=y) (y:=r) (Finset.mem_erase.2 ⟨Ne.symm ne,mc.1 wb⟩) fun t _ zn=>md' t zn;rw[pf fv,dv,pn (z5 (i:=p+1) hs (by omega))]at dq;have kq:js Q y u=js Q r u+mk:=by{simp[s,T,j,k,S,D]at dq;simpa[add_comm]using dq};rw[kq]at mg;exact z1 wb ne hf (eq_sub_of_add_eq' mg)}};have pm:∀i,p<=i->∀g∈B (Z i) (22*R),P y g=y g:=fun i hi g gi=>U y g fun u w su hm=>let ⟨hr,_⟩:=V u w su.1;by have:=hs.sep u hr i hi;have:=(md su.1).2;exact hm.elim (nb (by omega) gi) (t0 (v:=u) (by omega) gi)
 have pv:∀g∈B v (22*R),P y g=y g:=fun g gv=>U y g fun u w su hm=>let ⟨_,N0⟩:=V u w su.1;let N1:=fa u w N0 (md su.1).2;hm.elim (n2 N1 (by omega) gv).1 (n2 N1 (by omega) gv).2
 obtain⟨ch',o1,re,t0,t1,t2⟩:=(f2 hs).2 (E:=B v J) a1 a5 a6 a7 a8 b1 b2 (fun v' w' hr hf=>if N0:v'∈B v J then(bk v' hr N0 w' hf).elim else fa v' w' N0 (md hf).2) (fun a h=>by rw[hs.agr a h,N a fun e=>h ⟨p+1,by omega,e⟩]) (fun u h=>by rw[fd u];simp[show u≠ v from fun e=>h (Or.inr (e▸O.vr _ _))]) (fun u h hr=>dd u hr fun e=>h (Or.inr (e▸O.vr _ _))) (fun u hu hr mn=>by have N0:u∉B v J:=fun h=>hu (Or.inr h);rw[k0 hs fun i hi hb _=>by{have hw:i< p+Q.W:=by{by_contra h;push Not at h;have:=z6 hs.ch h (a4 u hr);have:=mb.1 hb;omega};rw[pf (o0.1 i hi),mn i hi (fun e=>N0 (by subst e;exact mc.1 hb)) hw];simp},q1,q1];exact Finset.sum_congr rfl fun t h=>by rw[md' t fun e=>N0 (e▸mc.1 (Finset.mem_erase.1 h).2)]) (fun u w hk hf=>hk.elim id fun bu=>(z3 hs u).1 (mf hf)|>.elim (fun ru=>(bk u ru bu w hf).elim) id) (fun u w hp=>let ⟨hr,N0⟩:=V u w hp;⟨hr,fun hk=>hk.elim (fun⟨i,hi,e⟩=>z5 hs hi (e▸hr)) N0⟩) (fun g h=>by change P y g=_;rw[pm p le_rfl g (j2 h),N g (nb (by dsimp[S,p0,D]at hd;omega) h)];exact hs.miss p le_rfl g (j2 h))
 obtain⟨X,lcd⟩:=qdf (u:=T) hs.fin (fun _ h=>A _ (j1 h)) j k ⟨vs _ j k,vI.2⟩ rfl (fun _=>rfl);let r':=qc0 Y r Z p;have l:∀g,r' g=if g∈B v R then z else P y g:=fun _=>rfl;have ca:((B v R).filter fun g=>@decide (P y g≠ z) (Cd _)).card=Q.M:=by rw[Finset.filter_congr (q:=fun g=>@decide (y g≠ z) (Cd _)) fun _ h=>by simp[pv _ (j2 h)],Q.vD y v fv,dv];simp[s,T,d0,jB]
 obtain⟨fr',l0⟩:=qdx (vT:=r') (Y.Qr y X).1 (fun _ hg=>by rw[l _,if_neg hg]) (fun _ hg=>by rw[l _,if_pos hg]) ca
 have lq:qL hn r'=qL hn r:=by have a:=(Y.Qr y X).2;change qL hn y=_ at lcd;change _=qL hn y at a;omega
 have sl:∀a b,Qo Q y a b->d.bus a<=H/\d.bus b<=H+D:=fun a b su=>let ⟨hr,_⟩:=V a b su.1;⟨a2 a hr,by have:=(md su.1).2;have:=bs b a;have:=C a b;have:=a2 a hr;omega⟩
 have l':=l;dsimp[r']at l';refine⟨⟨ch',o1,fr',fun g e=>by rw[l' g,if_neg fun h=>e ⟨p+1,le_rfl,h⟩];exact re g e,fun i hi g gi=>by rw[l' g];by_cases e:g∈B v R;{simp[e,z,z0]};rw[if_neg e,pm i (by omega) g gi,N g e];exact hs.miss i (by omega) g gi,fun u hu i hi=>by by_contra h;push Not at h;have bu:H+30*D<=d.bus u:=by{have:=bs (Z i) u;have:=hs.ch.qbp le_rfl (show p<=i by omega);have:(0:ℤ)<=(i-p)*(Q.D/2:ℕ):=by{nlinarith};have:=C u (Z i);omega};exact not_le.2 (hs.sep u ((fl r' r u fun g hg=>by rw[l g];by_cases e:g∈B v R;{rw[if_pos e];exact(A g (j2 e)).symm};rw[if_neg e];dsimp[P];rw[U y g fun a b su hm=>by obtain⟨ha,hb⟩:=sl a b su;have:=bs u g;have:=mb.1 hg;exact hm.elim (fun h1=>by have:=mb.1 h1;have:=C a g;have:=bs g a;omega) (fun b2=>by have:=mb.1 b2;have:=C b g;have:=bs g b;omega),N g e]).1 hu) i (by omega)) h⟩,fr',lq,t0,t1,t2,fun g hg=>by rw[l' g]at hg;by_cases e:g∈B v R;{simp[e,z,z0]at hg};rw[if_neg e]at hg;by_cases he:P y g=y g;{rw[he,N g e]at hg;exact Or.inl hg};obtain⟨a,b,su,hm⟩:=Y.QC he;obtain⟨ha,hb⟩:=sl a b su;have⟨u,fu,bu,gu⟩:∃u,F (P y) u/\d.bus u<=H+D/\g∈B u R:=by{rcases hm with h1|b2;{exact⟨a,Vg su,by omega,h1⟩};rcases su.2.1 with ex|co;{exact⟨b,VP su ex,hb,b2⟩};exfalso;apply hg;dsimp[P];rw[Y.Qq y a b su g (Or.inr b2)];simp[qQ,if_neg (fun h=>ec h co),co];exact dB Q _ _ _ b2};exact Or.inr ⟨u,(fl (P y) r' u fun t ht=>by rw[l t,if_neg fun tv=>by have:=mb.1 ht;have:=mb.1 tv;have:=bs v t;have:=bs t u;have:=hs.ch.h_step p le_rfl;have:=C u t;dsimp[v]at *;omega]).1 fu,gu⟩,fun S0 hS=>by{have S':∀u∈S0,Q.jE (P y) u/\¬Q.jE y u:=fun u hu=>by{obtain⟨h1,b2⟩:=hS u hu;have nu:u∉B v (5*R):=fun hi=>by{obtain⟨t,ht,z_⟩:=Q.jO r' r' u (by simp) h1;rw[l t]at z_;by_cases e:t∈B v R;{simp[e,z,z0]at z_};rw[if_neg e,pv t (bT hi ht (by omega)),N t e]at z_;exact z_ (A t (bT hi ht (by omega)))};have ms:∀t∈B u Q.r,t∉B v R:=fun t ht tv=>nu (bT' tv ht (by omega));exact⟨(L r' (P y) u fun t ht=>by rw[l t,if_neg (ms t ht)]).1 h1,fun hr=>b2 ((L _ _ u fun t ht=>N t (ms t ht)).1 hr)⟩};obtain⟨f,ij,hf⟩:=QR S0 S';exact⟨f,ij,fun u h=>let ⟨hp,_,e⟩:=hf u h;let ⟨hr,b⟩:=V (f u) u hp;⟨hr,b,e⟩⟩}⟩
end S1
end M1
variable {ctx:Qa G}{code:Qn ctx n hn}{lay:Qg ctx code}
section S45
open Classical Finset Function
set_option maxHeartbeats 800000 in
private lemma S4 {d:Qc lay} {rem:G->Fin n} {pts:ℤ->G} {p H:ℤ} (hbus:∀ q,rem q≠ z0 hn->d.bus q<=H+2*code.R) (hbp:H+code.L<=d.bus (pts p)) (hch:Qm d pts p):(∀ {x},Qj d rem pts p x->(∀ q,rem q≠ z0 hn->code.L+1000*code.R< ctx.qH q (pts p))->(∀ c,((qI code x pts p 0).exch c).key=0/\((qI code x pts p 0).exch c).instr=none)->Qj d (d.Qx rem) pts p (d.Qx x)/\(∀ m,qI code (d.Qx x) pts p m=qI code x pts p m)/\(∀ g,ctx.qH g (pts p)<=900*code.R->d.Qx rem g=rem g))/\(Qb hn rem->(∀ i,p<=i->∀ g∈ctx.qD (pts i) (22*code.R),rem g=z0 hn)->∀ er:Option G,(∀ tgt,er=some tgt->rem tgt≠ z0 hn/\ctx.qH (pts p) tgt=code.L)->∃ (ef:Fin code.C->Qz G (KM ctx code)) (vT:G->Fin n),(∀ c,Qi ctx 0 code.L (ef c).instr)/\Qb hn vT/\qL hn vT=(if er.isSome then qL hn rem-1 else qL hn rem)/\(∀ v,((ctx.qD v (10*code.R)).filter λ g=>@decide (vT g≠ rem g) (propDecidable _)).card<=code.C)/\(∀ g,ctx.qH g (pts p)<=50*code.L->er≠ some g->vT g=rem g)/\(∀ g,vT g≠ z0 hn->rem g≠ z0 hn\/∃ q,rem q≠ z0 hn/\ctx.qH g q<=code.L+2*code.R)/\∀ x,Qj d rem pts p x->(∀ c,(qI code x pts p 0).exch c=ef c/\(qI code x pts p 0).cargo c=z0 hn)->Qj d vT pts p (d.Qx x)/\∀ m,m≠ 0->qI code (d.Qx x) pts p m=qI code x pts p m):=by
 let ar:=code.vN;let as:=code.qaS;let aE:=lay.Qy;let aL:=code.qam;let ay:=code.jJ;let az:=code.jL;let ap:=code.qcV;let aJ:=code.qT;let aa:=ctx.jl;let aw:=ctx.vr;let aH:=vu ctx;let aB:=jY ctx;let aI:=qas G;let ag:=Qv code;let ad:=qW code lay.Qf;let aC:=v6 ctx code;let aK:=Vc ctx code;let an:=KM ctx code;let aD:=@Qb G n hn;let ao:=@qL G n hn;let F:=vt code;let B:=code.qY;let ab:=code.jv;let aF:=code.qA;let Z:=code.qB;let aj:=code.jp;let l:=qI code;let T:=lay.Qf;let ae:=vF code;let X:=qai code;let W:=jm code;let U:=ctx.qH;let E:=ctx.qD;let V:=code.R;let ah:=code.L;let ac:=code.r;let aG:=code.C;let au:=code.J;let ai:=z0 hn;let s:=G->Fin n;let al:=qaV code pts p;let Y:=Fin aG;let fE:=Qz G an;have aA (w:G) (t:Track):U w (aj w t)<=ac/2:=code.vo w t;have aq (a b:s) (w:G) (c:Fin aG):(∀ g∈E w (3*ac),a g=b g)->(B a w c↔ B b w c):=code.qby a b w c;have am (c:Fin aG) (a:s) (g:G):(∀ u t,ag c a u t->g≠ t/\g≠ aj u .upper)->T c a g=a g:=lay.QK c a g;have ak (c:Fin aG) (a:s) (u t:G):ag c a u t->T c a t=a (aj u .upper)/\T c a (aj u .upper)=a t:=lay.VE c a u t;have N (u v w:G):U u w<=U u v+U v w:=ctx.qJ u v w;have ax (u v:G):U 1 (u⁻¹*v)=U u v:=ctx.jT u v;have I (u v:G):U u v=U v u:=ctx.qK u v;have af:0< ac/\10*ac< V/\0< V/\2∣code.D/\0< code.D/\100*V< code.D/\ah=100*code.D/\au=100*ah/\code.W=10^6/\code.K=1000:=cc (code:=code);have d2:2*(code.D/2)=code.D:=d2_eq (code:=code);have sL (v:G) (c:Fin aG):U v (F v c)<=V:=qcN code v c;have bU (a b:G):d.bus a-d.bus b<=U a b:=d.vO a b;let Q w:=aj w .upper;have cL (w:G):U w (Q w)<=ac/2:=code.vo w .upper;have r0 {z:s}:l z pts p 0=(Z z (pts p)).upper:=(by dsimp [l,Z];rw [rtU (m:=0) le_rfl,add_zero]);let A (a b:s) (v:G):=((E v (10*V)).filter λ g=>a g≠ b g).card
 have mB {v g:G} {k:ℕ}:g∈E v k↔ U v g<=k:=ctx.qO v g k
 have yA {a b:s} {v:G} {r1 r2 k:ℕ} (hr:r1<=r2) (h:((E v r2).filter λ g=>a g≠ b g).card<=k):
  ((E v r1).filter λ g=>@decide (b g≠ a g) (propDecidable _)).card<=k:=
  le_trans (card_le_card λ _ hg=>by simp [mem_filter] at hg ⊢;exact ⟨mB.2 (le_trans (mB.1 hg.1) hr),Ne.symm hg.2⟩) h
 have yB {a b a' rd:s} {c:Y} {v:G} {k:ℕ} (h:A a b v<=k) (e:∀ g,g∈E v (10*V)->a' g≠ b g->T c rd g≠ rd g\/a g≠ b g):
  ((E v (10*V)).filter λ g=>a' g≠ b g).card<=k+1:=
  le_trans (card_le_card (t:=(E v (10*V)).filter (λ g=>T c rd g≠ rd g)∪(E v (10*V)).filter λ g=>a g≠ b g)
   λ g hg=>by simp [mem_filter,mem_union] at hg ⊢;exact (e g hg.1 hg.2).elim (λ h1=>Or.inl ⟨hg.1,h1⟩) λ h2=>Or.inr ⟨hg.1,h2⟩) (le_trans (card_union_le _ _) (by have hT:((E v (10*V)).filter λ g=>T c rd g≠ rd g).card<=1:=(by convert lay.QW c rd v using 2;ext g;simp [E,V,T]);have h':((E v (10*V)).filter λ g=>a g≠ b g).card<=k:=h;omega))
 have yC {u t q g:G} {k:ℕ} (hd:U u t<=ah+V) (hu:ah+k+2*V< U u q) (hg:g∈E q k):
  g≠ t/\g≠ aj u .upper:=by
  have:=(af).2.1;rw [mB] at hg;have:=aA u .upper;have:=N u t q;have:=N u (aj u .upper) q;have:=I t q;have:=I (aj u .upper) q;exact ⟨λ e=>by subst e;omega,λ e=>by subst e;omega⟩
 have yD {u t q a:G} (hd:U u t<=ah+V) (hu:ah+24*V< U u q) (ha:a∈E u (7*ac)\/a∈E t (7*ac)):a∉E q V:=λ h=>by
  have:=(af).2.1;rw [mB] at h;rcases ha with h1|h1<;>rw [mB] at h1
  · have:=N u a q;have:=I a q;omega
  · have:=N u t a;have:=N u a q;have:=I a q;omega
 have yE {u t w' t':G} (hn:w'∉E u au) (hd:U u t<=ah+V) (hd':U w' t'<=ah+V):
  ¬vE code w' t' u t:=by
  have ⟨_,hR,_,_,_,_,hL,hJ,_,_⟩:=af;rw [mB,not_le] at hn;simp only [vE,not_or,not_le];dsimp [V,ah,au,U] at*;rw [hJ,hL] at hn;have:=N u t' w';have:=N u t w';have:=N t t' w';have:=I t' w';have:=I t w';have:=I u w';have:=I u t';have:=I t t';omega
 have yF (v:G) (c:Y):U v (aj (F v c) .upper)<=V:=by
  dsimp [V,ac,aG] at*;have:=N v (F v c) (aj (F v c) .upper);have:=aA (F v c) .upper
  have:U v (F v c)=10*(c.val+1)*ac:=by
   dsimp [F,U];rw [vt,ctx.vj,<-ctx.qdN,ctx.qcf,
    show (0:ℤ)-10*(c.val+1:ℤ)*ac= -((10*(c.val+1)*ac:ℕ):ℤ) by push_cast;ring,Int.natAbs_neg,Int.natAbs_natCast]
  rw [code.hR];have:=code.hC;have:c.val+1<=aG:=c.isLt;have:=Nat.mul_le_mul_right ac (Nat.mul_le_mul_left 10 this);have:=Nat.div_le_self ac 2
  have:10*aG*ac+ac<=100*(aG+1)*ac:=by nlinarith
  dsimp [V,ac,aG] at*;omega
 have yG {c:Y} {x:s} {u:G} {ef:fE} (h:W c x u=some ef):B x u c:=by simp [W,jm] at h;exact h.1.1
 have yH {c:Y} {x:s} {u t:G} (h:X c x u t):B x u c/\U u t<=ah+V:=by obtain ⟨_,hp,δ,_,hδ,ht,_,_⟩:=h;exact ⟨yG hp,ht▸vY code c u δ hδ⟩
 have yI {c:Y} {x y:s} {u:G} (hf:B x u c↔ B y u c) (hd:B y u c->ab x u c=ab y u c):((W c x u).map (·.key)).getD 0=((W c y u).map (·.key)).getD 0:=congrArg (λ o:Option _=>(o.map (·.key)).getD 0) (qa8 hf hd)
 have yJK (r:s) (c:Y) (u:G):=qa7 ctx au ((E u au).filter λ w=>w≠ u/\(W c r w).isSome) u (filter_subset _ _) λ w=>((W c r w).map (·.guess)).getD 0-ae c r w
 let yJ r c u:=(yJK r c u).choose
 have yK {r:s} {c:Y} {u w:G} (hw:w∈E u au) (hn:w≠ u) {ef:fE} (hp:W c r w=some ef):yJ r c u≠ ef.guess-ae c r w:=by simpa [yJ,hp] using (yJK r c u).choose_spec w (mem_filter.2 ⟨hw,hn,by simp [hp]⟩)
 have yL {c:Y} {x y:s} {u w:G} {K:Fin an} (i:¬B y u c) (j:((W c x u).map (·.key)).getD 0=K) (f:∀ z,z≠ u->z≠ w->z∈E w au->((W c x z).map (·.key)).getD 0=((W c y z).map (·.key)).getD 0):
  ae c x w=ae c y w+if w∈E u au/\w≠ u then K else 0:=by
  dsimp [ae];rw [qeF,qeF];by_cases h:w∈E u au/\w≠ u
  · have b:u∈(E w au).erase w:=mem_erase.2 ⟨h.2.symm,(ctx.qa5 _ _ _).1 h.1⟩
    rw [if_pos h,<-add_sum_erase _ _ b,<-add_sum_erase (a:=u) _ _ b,j,sum_congr rfl λ z hz=>f z (mem_erase.1 hz).1 (mem_erase.1 (mem_erase.1 hz).2).1 (mem_erase.1 (mem_erase.1 hz).2).2];simp [W,jm,show ¬code.qY y u c from i,add_comm]
  · rw [if_neg h,add_zero];exact sum_congr rfl λ z hz=>f z
     (λ e=>h ⟨e▸(ctx.qa5 _ _ _).1 (mem_erase.1 hz).2,λ e'=>(mem_erase.1 hz).1 (e.trans e'.symm)⟩) (mem_erase.1 hz).1 (mem_erase.1 hz).2
 have yM {O z:s} {c:Y} {tg:G} (i:∀ g,U g tg<=6*ac->z g=O g) (m:∀ w,B (update O tg ai) w c↔ B O w c) (j:∀ w,B O w c->tg∉E w ac):
  (∀ w,B (update z tg ai) w c↔ B z w c)/\(∀ w,B z w c->tg∉E w ac):=by
  have f:∀ w,U w tg<=3*ac->∀ g∈E w (3*ac),z g=O g:=λ w b g hg=>
   i g (by rw [mB] at hg;have:=N g w tg;rw [I g w] at this;omega)
  exact ⟨λ w=>if b:U w tg<=3*ac then by
   rw [aq _ (update O tg ai) w c λ g hg=>if e:g=tg then by simp [e] else by simp [update_of_ne e,f w b g hg],m w,<-aq z O w c (f w b)]
   else aq _ _ w c λ g hg=>update_of_ne (λ e=>by subst e;rw [mB] at hg;omega) _ _,
   λ w b=>if h:U w tg<=3*ac then j w ((aq z O w c (f w h)).1 b) else by rw [mB];omega⟩
 have yO {i:ℤ} {q:G} (hq:d.bus q<=H+2*V) (hi:p+1<=i):
  d.bus q+ah+(code.D/2:ℕ)<=d.bus (pts i)+2*V:=by
  have:=Int.mul_le_mul_of_nonneg_right (show (1:ℤ)<=i-p by omega) (Nat.cast_nonneg (code.D/2));have:=hch.qbp le_rfl (show p<=i by omega);linarith
 have yQ {i:ℤ} {u t g:G} {r:ℕ} (b:d.bus t<=H+2*V) (hu:U (pts p) (aj u .upper)<=V) (c:p+1<=i) (hr:r<=22*V) (f:g∈E (pts i) r):
  g≠ t/\g≠ aj u .upper:=by
  have ⟨_,hR,_,_,_,hRD,hL,_,_,_⟩:=af;have:=d2;have:=yO b c;have:=Int.mul_le_mul_of_nonneg_right (show (1:ℤ)<=i-p by omega) (Nat.cast_nonneg (code.D/2));have:=hch.qbp le_rfl (show p<=i by omega);have:=bU (pts i) t;have:=bU (pts i) (aj u .upper);have:=bU (aj u .upper) (pts p);have:=I (aj u .upper) (pts p);rw [mB] at f;exact ⟨λ e=>by subst e;omega,λ e=>by subst e;omega⟩
 have yR {R:s} {c:Y} {k:ℕ} {i:ℤ} {w:G} (h:k<=aG) (m:∀ v,A R rem v<=k) (b:B R w c) (j:p+1<=i):
  ah+24*V< U w (pts i):=by
  have ⟨_,hR,_,_,_,hRD,hL,_,_,_⟩:=af;have:=d2;obtain ⟨q,e,f⟩:=code.v3 rem R w c (le_trans (yA (r1:=ac/2) (by omega) (m w)) h) b;rw [mB] at e;have:=yO (hbus q f) j;have:=bU w q;exact qcz (d:=d) (by omega)
 have yS {R:s} {k:ℕ} {i:ℤ} {w:G} (f:k<=aG) (j:∀ v,A R rem v<=k) (b:aF R w) (h:p<=i):
  50*code.D< U w (pts i):=by
  have ⟨_,hR,_,_,_,hRD,hL,_,_,_⟩:=af;have:=d2;obtain ⟨q,c,e⟩:=code.jO rem R w (le_trans (yA (r1:=ac) (by omega) (j w)) f) (code.jS _ _ b);rw [mB] at c;have:=hbus q e;have:=bU w q;have:=hch.qbp le_rfl h
  have:(0:ℤ)<=(i-p)*((code.D/2:ℕ):ℤ):=Int.mul_nonneg (by omega) (Nat.cast_nonneg _)
  exact qcz (d:=d) (by have:=I w q;omega)
 have yT {R x:s} {c:Y} (hs:Qj d R pts p x) {u:G} (hu:B R u c) {i:ℤ} (hi:p<=i):21*V< U (pts i) u:=by
  by_contra h;push Not at h;obtain ⟨q,hq,hl⟩:=qap code hu;rw [mB] at hq
  have:=(af).2.1;exact hl (hs.miss i hi q (mB.2 (by have:=N (pts i) u q;omega)))
 have yU {R x:s} {c:Y} (hs:Qj d R pts p x) {i:ℤ} (hi:p<=i):¬B R (F (pts i) c) c:=λ hr=>by have:=yT hs hr hi;have:=sL (pts i) c;rw [I] at*;omega
 have yV {R x:s} {c:Y} (e:Qj d R pts p x) {u:G} (h:∀ i,p<=i->u≠ F (pts i) c):B x u c↔ B R u c:=by
  have:=(af).2.1;by_cases hn:∃ i,p<=i/\U (pts i) u<=21*V
  · obtain ⟨i,b,f⟩:=hn;exact ⟨λ hx=>(h i b (Qj.qeP e b hx f)).elim,λ hr=>(not_lt_of_ge f (yT e hr b)).elim⟩
  · push Not at hn;exact aq x R u c λ g hg=>e.agr g λ ⟨i,b,hgi⟩=>qd4 (by dsimp [V,ac,U] at*;have:=hn i b;omega) hgi hg
 have yW {R x:s} {c:Y} (hs:Qj d R pts p x) {u:G} (hr:B R u c):ab x u c=ab R u c:=by have:=(af).2.1;exact aL x R u c λ g hg=>hs.agr g λ ⟨i,hi,hgi⟩=>qd4 (by dsimp [V,ac,U] at*;have:=yT hs hr hi;omega) hgi hg
 have yX {R x:s} {c:Y} (hs:Qj d R pts p x) {i:ℤ} (hi:p<=i) (hn:i≠ p):W c x (F (pts i) c)=none:=by simp [W,jm,as x (pts i) c (hs.onCh.2.1 i hi),ar x (pts i) c (hs.onCh.2.1 i hi),F,vt,hs.onCh.2.2.1 i hi,hn]
 have yY {R x:s} {c:Y} (b:Qj d R pts p x) {z:G} (j:z≠ F (pts p) c):
  ((W c x z).map (·.key)).getD 0=((W c R z).map (·.key)).getD 0:=
  if h:∃ i,p<=i/\z=F (pts i) c then by obtain ⟨i,f,rfl⟩:=h;rw [yX b f λ e=>j (by rw [e])];simp [W,jm,show ¬code.qY R (F (pts i) c) c from yU b f]
  else yI (yV b λ i f e=>h ⟨i,f,e⟩) (yW b)
 have yZ {c:Y} {x y:s} {K0 K1:Set G} (j:∀ g,g∉K0->x g=y g) (P:∀ u,u∉K1->(B x u c↔ B y u c)) (hdc:∀ u,u∉K1->B y u c->ab x u c=ab y u c) (hks:∀ u,u∉K1->B y u c->ae c x u=ae c y u) (o:∀ u t,u∉K1->B y u c->U u t<=ah+V->∀ a,(a∈E u (7*ac)\/a∈E t (7*ac))->a∉K0) (hcx:∀ u t,u∈K1->X c x u t->∀ u' t',u'∉K1->B y u' c->U u' t'<=ah+V->¬vE code u' t' u t) (hcy:∀ u t,u∈K1->X c y u t->∀ u' t',u'∉K1->B y u' c->U u' t'<=ah+V->¬vE code u' t' u t) {g:G} (hhx:∀ u t,u∈K1->ag c x u t->g≠ t/\g≠ aj u .upper) (S:∀ u t,u∈K1->ag c y u t->g≠ t/\g≠ aj u .upper) (hgK:g∉K0):
  T c x g=T c y g:=by
  have hR:=(af).2.1;have M:∀ u t,u∉K1->(X c x u t↔ X c y u t):=λ u t f=>by have hm:=qa8 (P u f) (hdc u f);by_cases m:B y u c<;>simp [X,qai,hm]<;>[rw [show vF code c x u=vF code c y u from hks u f m];simp [jm,show ¬code.qY y u c from m]]
  have R:∀ u t,u∉K1->B y u c->(X c x u t\/X c y u t)->(ag c x u t↔ ag c y u t):=λ u t f m hp0=>by
   have hbp:=M u t f;have J:=(yH (hp0.elim hbp.1 id)).2
   have hsw:∀ a,(a∈E u (7*ac)\/a∈E t (7*ac))->vp x t (Q u) a=vp y t (Q u) a:=λ a D=>
    if e1:a=t then by subst e1;rw [jA,jA];exact j _ (o u a f m J _ (Or.inl (mB.2 (by dsimp [Q];have:=aA u .upper;omega))))
    else if e2:a=Q u then by subst e2;rw [jy,jy];exact j _ (o u t f m J t (Or.inr (aw _ _)))
    else by rw [jz x e1 e2,jz y e1 e2,j a (o u t f m J a D)]
   have hid:∀ (z:s) w,4*ac< U w t->4*ac< U w u->W c (vp z t (Q u)) w=W c z w:=λ z w h1 h2=>
    qar code c _ z w λ a D=>by rw [mB] at D;refine jz z (λ e=>by rw [e] at D;omega) λ e=>by rw [e] at D;have:=N w (Q u) u;have:=cL u;rw [I (Q u) u,I w u] at*;omega
   have O:∀ w,(U w t<=4*ac\/U w u<=4*ac)->W c (vp x t (Q u)) w=W c (vp y t (Q u)) w/\W c x w=W c y w:=λ w hw=>by
    have D:∀ a∈E w (3*ac),a∈E u (7*ac)\/a∈E t (7*ac):=λ a D=>by rw [mB] at D;rcases hw with h|h<;>[exact Or.inr (mB.2 (by have:=N t w a;rw [I t w] at this;omega));exact Or.inl (mB.2 (by have:=N u w a;rw [I u w] at this;omega))]
    exact ⟨qar code c _ _ w λ a h=>hsw a (D a h),qar code c _ _ w λ a h=>j a (o u t f m J a (D a h))⟩
   have h1:=λ (a b:s) (p0:X c a u t↔ X c b u t) (cb:∀ u' t',u'∈K1->X c b u' t'->¬vE code u t u' t') (pb:∀ u' t',u'∉K1->(X c b u' t'↔ X c a u' t')) (nr:∀ w,(U w t<=4*ac\/U w u<=4*ac)->W c (vp a t (Q u)) w=W c (vp b t (Q u)) w/\W c a w=W c b w) (r:ag c a u t)=>
    (⟨p0.1 r.1,λ u' t' hn C=>if i:u'∈K1 then cb u' t' i C else r.2.1 u' t' hn ((pb u' t' i).1 C),λ w=>
     if C:4*ac< U w t/\4*ac< U w u then by simpa [W] using hid b w C.1 C.2
     else by push Not at C;have hw':=nr w (by omega);dsimp [W] at hw';rw [<-hw'.1,<-hw'.2];exact r.2.2 w⟩:ag c b u t)
   exact ⟨h1 x y hbp (λ u' t' i C=>hcy u' t' i C u t f m J) (λ u' t' i=>(M u' t' i).symm) O,h1 y x hbp.symm (λ u' t' i C=>hcx u' t' i C u t f m J) M λ w hw=>⟨(O w hw).1.symm,(O w hw).2.symm⟩⟩
  by_cases h':∃ u t,ag c y u t/\(g=t\/g=Q u)
  · obtain ⟨u,t,r,hg⟩:=h';have f:u∉K1:=λ i=>hg.elim (S u t i r).1 (S u t i r).2
    obtain ⟨m,J⟩:=yH r.1;have L:=(R u t f m (Or.inr r.1)).2 r
    rcases hg with rfl|rfl
    · rw [(ak c x u g L).1,(ak c y u g r).1];exact j _ (o u g f m J _ (Or.inl (mB.2 (by have:=aA u .upper;omega))))
    · rw [(ak c x u t L).2,(ak c y u t r).2];exact j _ (o u t f m J t (Or.inr (aw _ _)))
  · push Not at h';rw [am c y g λ u t h=>h' u t h,am c x g λ u t L=>if i:u∈K1 then hhx u t i L else
     h' u t ((R u t i ((P u i).1 (yH L.1).1) (Or.inl L.1)).1 L),j g hgK]
 have ya {R x:s} {c:Y} {k:ℕ} (b:Qj d R pts p x) (hk:k< aG) (P:∀ v,A R rem v<=k) (hf:∀ q,rem q≠ ai->ah+1000*V< U q (pts p)) (S:((l x pts p 0).exch c).key=0/\((l x pts p 0).exch c).instr=none):
  Qj d (T c R) pts p (T c x)/\(∀ v,((E v (10*V)).filter λ g=>T c R g≠ rem g).card<=k+1)/\(∀ m,l (T c x) pts p m=l x pts p m)/\(∀ c',(l (T c x) pts p 0).exch c'=(l x pts p 0).exch c')/\(∀ g,U g (pts p)<=900*V->T c R g=R g):=by
  have ⟨_,hR,_,_,_,_,hL,_,_,_⟩:=af;have L:∀ u,B R u c->ah+999*V< U u (pts p):=λ u hu=>by obtain ⟨q,hq,hl⟩:=code.v3 rem R u c (le_trans (yA (r1:=ac/2) (by omega) (P u)) (show k<=aG by omega)) hu;rw [mB] at hq;have:=hf q hl;have:=N q u (pts p);rw [I q u] at this;omega
  have C:∀ u,B R u c->∀ i,p<=i->ah+24*V< U u (pts i):=λ u hu i hi=>if o:i=p then by rw [o];have:=L u hu;omega else yR (by omega) P hu (by omega);let K1:Set G:={u|∃ i,p<=i/\u=F (pts i) c};have D:∀ u,u∉K1->(B x u c↔ B R u c):=λ u hu=>yV b λ i hi e=>hu ⟨i,hi,e⟩;have M:W c x (F (pts p) c)=some ((Z x (pts p)).upper.exch c):=(by dsimp [W,F,Z];simp [jm,as x (pts p) c (b.onCh.2.1 p le_rfl),ar x (pts p) c (b.onCh.2.1 p le_rfl),b.onCh.2.2.1 p le_rfl,vt]);rw [r0] at S
  have r:∀ u t,u∈K1->¬X c x u t:=by
   rintro u _ ⟨i,hi,rfl⟩ ⟨_,he,_,hi',_⟩;by_cases o:i=p
   · subst o;rw [show jm code c x (vt code (pts i) c)=_ from M] at he;cases he;rw [S.2] at hi';cases hi'
   · rw [show jm code c x (F (pts i) c)=none from yX b hi o] at he;cases he
  have J:∀ u t,u∈K1->¬X c R u t:=(by rintro u _ ⟨i,hi,rfl⟩ ⟨_,he,_⟩;exact yU b hi (yG he));have hag:=λ g hg=>yZ (g:=g) (K0:=al) (K1:=K1) b.agr D (λ _ _=>yW b) (λ u _ _=>by simpa using yL (w:=u) (K:=0) (yU b le_rfl) (by rw [M];exact S.1) λ z hz _ _=>yY b hz) (λ u t _ hr hd a O ⟨i,hi,hai⟩=>yD hd (C u hr i hi) O hai) (λ u t j he=>(r u t j he).elim) (λ u t j he=>(J u t j he).elim) (λ u t j hs'=>(r u t j hs'.1).elim) (λ u t j hs'=>(J u t j hs'.1).elim) hg
  have f:∀ i,p<=i->aF (T c x) (pts i)/\code.qB (T c x) (pts i)=code.qB x (pts i):=λ i hi=>by
   have O:∀ g∈E (pts i) (20*V),T c x g=x g:=λ g hg=>am c x g λ u t hsu=>
    if j:u∈K1 then (r u t j hsu.1).elim else yC (yH hsu.1).2 (by have:=C u ((D u j).1 (yH hsu.1).1) i hi;omega) hg
   exact ⟨(ay _ _ _ O).2 (b.onCh.2.1 i hi),az _ _ _ λ g hg=>O g (aa _ (by omega) hg)⟩
  have hc':=λ v=>yB (P v) λ g _ hn=>if h:T c R g=R g then Or.inr (by rwa [<-h]) else Or.inl h
  refine ⟨⟨b.ch,⟨b.onCh.1,λ i hi=>(f i hi).1,λ i hi=>by rw [(f i hi).2];exact b.onCh.2.2.1 i hi,
   λ i hi=>by rw [(f i hi).2];exact b.onCh.2.2.2.1 i hi,λ i hi=>by rw [(f i hi).2];exact b.onCh.2.2.2.2 i hi⟩,(aE c R b.fin).1,hag,λ i hi g hg=>by rw [am c R g λ u t hsu=>yC (yH hsu.1).2 (by have:=C u (yH hsu.1).1 i hi;omega) hg];exact b.miss i hi g hg,
   λ v hv i hi=>yS (by omega) hc' hv hi⟩,hc',λ m=>by dsimp [l];by_cases j:0<=m<;>[rw [rtU j,rtU j,(f (p+m) (by omega)).2];rw [rtL (by omega),rtL (by omega),(f (p+(-1-m)) (by omega)).2]],λ _=>by rw [r0,r0];dsimp [Z];rw [(f p le_rfl).2],
   λ g hg=>am c R g λ u t hsu=>yC (q:=pts p) (k:=900*V) (yH hsu.1).2 (by have:=L u (yH hsu.1).1;omega) (mB.2 (by rwa [I]))⟩
 let yb (r:aK) (c:Y) (ef:fE):aK:={ r with exch:=update r.exch c ef }
 let dE (r:s) (v pred:G) (c:Y) (ef:fE):s:= aJ (code.qX r v pred) v ⟨true,some pred,none,yb aC c ef,aC⟩
 have yc {R:s} {c:Y} {v pr:G} {ef:fE} (hf:aD R) (hm:∀ g∈E v (22*V),R g=ai) (hl:code.D/2<=U 1 pr) (hh:U 1 pr<=code.D) (hv:Qi ctx 0 ah ef.instr):
  let b:=dE R v pr c ef
  aD b/\ao b=ao R+code.M/\(∀ g,g∉E v V->b g=R g)/\
  aF b v/\B b (F v c) c/\
  ab b (F v c) c=⟨true,ef,aI an,ai,ai⟩/\(∀ u,B b u c↔ u=F v c\/B R u c)/\(∀ u,B R u c->u≠ F v c->ab b u c=ab R u c)/\(∀ u,B R u c->u∈E (F v c) au->ae c b u=ae c R u+ef.key)/\((E v V).filter λ g=>b g≠ ai).card=code.M:=by
  have hR:=(af).2.1;set up:aK:=yb aC c ef;set bd:V3 ctx code:=⟨true,some pr,none,up,aC⟩;set x1:=code.qX R v pr;set b:=aJ x1 v bd
  have o:RecOk up:=⟨vI.1,λ c'=>by
   simp [up,yb];by_cases h:c'=c
   · subst h;simpa using hv
   · simpa [h] using vI.2 c'⟩
  have hbd:bd.Valid ctx code.D ah:=⟨aH _ _ _ hl hh,aB _ _,o.1,vI.1,o.2,vI.2⟩;have S:=(code.jQ R v pr (λ g hg=>hm g (aa _ (by omega) hg)) hl hh).1;have i:=code.jC x1 v bd S hbd;have hdc:=code.jD x1 v bd S hbd;have r:=as b v c i;have m:ab b (F v c) c=⟨true,ef,aI an,ai,ai⟩:=(by change ab b (v*ctx.z (10*(c.val+1)*ac)) c=_;dsimp [ac,ab];rw [ar b v c i,hdc];simp [bd,up,yb,aC,jB,ai,aI,an]);have ho:∀ g,g∉E v V->b g=R g:=λ g hg=>by change aJ x1 v bd g=R g;dsimp [aJ];rw [code.jt _ _ _ _ hg];exact code.jP _ _ _ _ hg
  have C:∀ u,B R u c->V+4*ac< U v u:=λ u f=>by by_contra h;push Not at h;obtain ⟨q,hq,j⟩:=qap code f;rw [mB] at hq;exact j (hm q (mB.2 (by have:=N v u q;omega)))
  have O:∀ u,B b u c↔ u=F v c\/B R u c:=λ u=>
   if h1:u∈E v (V+4*ac) then by
    have hnr:¬B R u c:=λ f=>by rw [mB] at h1;linarith [C u f]
    simp [hnr,or_false];exact if f:u∈E v (V+ac) then ⟨λ hu=>code.qag b v u c i hu f,λ e=>e▸r⟩
    else ⟨λ hu=>by
     obtain ⟨q,hq,j⟩:=qap code hu;rw [mB] at hq h1 f;rw [ho q λ hi=>by rw [mB] at hi;have:=N v q u;rw [I q u] at this;omega] at j
     exact (j (hm q (mB.2 (by have:=N v u q;omega)))).elim,
     λ e=>(f (by rw [e,mB];have:=sL v c;dsimp [F,V,ac] at*;omega)).elim⟩
   else by
    have hn:u≠ F v c:=λ e=>h1 (by rw [e,mB];have:=sL v c;dsimp [F,V,ac] at*;omega);simp [hn,false_or];exact aq b R u c λ g hg=>ho g λ hv=>h1 (mB.2 (by rw [mB] at hg hv;have:=N v g u;rw [I u g] at hg;omega))
  have hdo:∀ u,B R u c->u≠ F v c->ab b u c=ab R u c:=λ u f _=>aL b R u c λ g hg=>ho g (nb (by linarith [C u f]) hg);have J:¬B R (F v c) c:=λ f=>by have:=sL v c;linarith [C _ f]
  have P:=qdf hf (λ g hg=>hm g (aa _ (by omega) hg)) hl hh o rfl (λ _=>rfl);refine ⟨P.1,P.2,ho,i,r,m,O,hdo,λ u hu hw=>?_,?_⟩
  · have:=yL (x:=b) (y:=R) (u:=F v c) (w:=u) (K:=ef.key) J (by dsimp [ab] at m;dsimp [W];rw [jm,if_pos ⟨r,by rw [m]⟩,m];rfl)
     λ z hz _ _=>yI (by dsimp [B] at*;rw [O z];simp [hz]) λ f=>hdo z f hz
    rwa [if_pos ⟨hw,λ e=>J (e▸hu)⟩] at this
  · have L:=code.vD b v i;rw [hdc] at L;simp [bd,up,yb,aC,jB] at L;convert L using 2
 have yd {R x:s} {c:Y} {k:ℕ} {ef:fE} {eK:Option G} (P:Qj d R pts p x) (hk:k< aG) (hc:∀ v,A R rem v<=k) (hbp:H+ah<=d.bus (pts p)) (hm:∀ i,p<=i->∀ g∈E (pts i) (22*V),rem g=ai) (h0e:(l x pts p 0).exch c=ef) (h0g:(l x pts p 0).cargo c=ai) (hmk:ef.key=yJ R c (F (pts p) c)) (heN:eK=none->ef.instr=none) (heS:∀ t,eK=some t->rem t≠ ai/\U (pts p) t=ah/\ef.instr=some ((pts p)⁻¹*t)/\
  ef.guess=ae c R (F (pts p) c)/\(∀ w,B (update rem t ai) w c↔ B rem w c)/\
  (∀ w,B rem w c->t∉E w ac)/\(∀ g,U g (pts p)<=50*ah->R g=rem g)):
  let C:=dE R (pts p) ((pts p)⁻¹*pts (p+1)) c ef;let r':s:=λ g=>if al g then ai else T c C g
  Qj d r' pts p (T c x)/\aD r'/\ao r'=(if eK.isSome then ao R-1 else ao R)/\(∀ v,((E v (10*V)).filter λ g=>r' g≠ rem g).card<=k+1)/\(∀ m,m≠ 0->l (T c x) pts p m=l x pts p m)/\(∀ c',(l (T c x) pts p 0).exch c'=(l x pts p 0).exch c')/\(∀ c',c'≠ c->(l (T c x) pts p 0).cargo c'=(l x pts p 0).cargo c')/\(∀ g,U g (pts p)<=50*ah->(eK=some g->r' g=ai)/\(eK≠ some g->r' g=R g))/\(∀ g,r' g≠ ai->R g≠ ai\/∃ q,rem q≠ ai/\U g q<=ah+2*V):=by
  have ⟨_,hR,_,_,_,hRD,hL,hJ,_,_⟩:=af;set v:=pts p;set u:=F v c;set pr:=v⁻¹*pts (p+1);have j3:code.D/2<=U 1 pr:=(by rw [ax];exact P.ch.step_lo p le_rfl);have j4:U 1 pr<=code.D:=by rw [ax];exact P.ch.step_hi p le_rfl
  have j5:Qi ctx 0 ah ef.instr:=by cases r:eK with
   | none=>rw [heN r];exact aB _ _
   | some t=>rw [(heS t r).2.2.1];exact aH _ _ _ (Nat.zero_le _) (by rw [ctx.jT];exact (heS t r).2.1.le)
  have j6:=sL v c;have j7:=yF v c;have hf1:=λ w (O:B R w c) (i:ℤ) (L:p+1<=i)=>yR (by omega) hc O L;obtain ⟨hfd,_,hdo,_,hsd,hdd,hsf,j2,hki,hlb⟩:=yc P.fin (P.miss p le_rfl) j3 j4 j5;have k0:code.qY (dE R v pr c ef) u c:=hsd;have k1:code.jv (dE R v pr c ef) u c=⟨true,ef,aI an,ai,ai⟩:=hdd;set C:=dE R v pr c ef;set r':s:=λ g=>if al g then ai else T c C g;have j8:∀ g,g∈E v (22*V)->U g v<=50*ah:=λ g j=>(by rw [mB] at j;rw [I,hL];omega);have j9:∀ g∈E v (22*V),eK≠ some g:=λ g j h=>(by rw [mB] at j;have hdt:=(heS g h).2.1;dsimp [v,U] at j hdt;rw [hdt,hL] at j;omega);have z8:=P.onCh.2.1 p le_rfl;have k2:code.qY x u c:=as x v c z8;have k3:code.jv x u c=⟨true,ef,(Z x v).lower.exch c,ai,(Z x v).lower.cargo c⟩:=(by rw [r0] at h0e h0g;dsimp [ab,Z,ai,z0,u,F];rw [vt,ar x v c z8];simp [v,P.onCh.2.2.1 p le_rfl];exact ⟨h0e,h0g⟩);have k4:¬B R u c:=yU P le_rfl;let K1:Set G:={w|(∃ i,p<=i/\w=F (pts i) c)\/w∈E u au};have k5:=λ (w:G) (O:¬∃ i,p<=i/\w=F (pts i) c)=>yV P (u:=w) λ i L e=>O ⟨i,L,e⟩;have k6:∀ w,B R w c->¬(∃ i,p<=i/\w=F (pts i) c):=λ w J h=>(by obtain ⟨i,L,e⟩:=h;exact yU P L (e▸J));have k7:=λ w=>yL (K:=ef.key) k4 (by simp [W,jm,k2,k3]) (w:=w) λ z hz _ _=>yY P hz;have k8:=λ w (O:w∉E u au\/w=u)=>by have:=yL (x:=C) (y:=R) (u:=u) (w:=w) (K:=ef.key) k4 (by simp [W,jm,k0,k1]) λ z hz _ _=>yI (by rw [hsf z];have:z≠ F (pts p) c:=hz;simp [this]) λ J=>j2 z J hz;rwa [if_neg λ ⟨h1,h2⟩=>O.elim (· h1) h2,add_zero] at this
  have k9:=λ (z:s) (hp':∀ w,B R w c->w∈E u au->W c z w=W c R w) (hk':∀ w,B R w c->w∈E u au->ae c z w=ae c R w+ef.key) w J O t (he:X c z w t)=>(by obtain ⟨_,S,_,_,_,_,_,mg⟩:=he;dsimp [W,ae] at hp' hk';rw [hp' w J O] at S;rw [hk' w J O,hmk] at mg;exact yK O (λ e=>k4 (e▸J)) S (eq_sub_of_add_eq' mg):False)
  have w0:=k9 x (λ w J _=>qa8 (k5 w (k6 w J)) (yW P)) λ w J O=>by rw [k7 w,if_pos ⟨O,λ e=>k4 (by rw [<-e];exact J)⟩]
  have w1:=k9 C (λ w J _=>qa8 (by dsimp [B] at hsf ⊢;rw [hsf w];exact ⟨λ h=>h.elim (λ e=>(k4 (by dsimp [u];rwa [<-e])).elim) id,Or.inr⟩) λ h=>j2 w h λ e=>k4 (by dsimp [u];rwa [<-e])) hki
  have w2:∀ {δ t:G},ef.instr=some δ->t=qah code c u δ->∃ tg,eK=some tg/\t=tg:=λ {δ t} hi' ht=>by cases r:eK with
   | none=>rw [heN r] at hi';cases hi'
   | some tg=>rw [(heS tg r).2.2.1] at hi';cases hi';exact ⟨tg,rfl,by rw [ht,qbg];dsimp [v];group⟩
  let Pv (w t:G):=(w=u/\∃ tg,eK=some tg/\t=tg)\/(B R w c/\w∉E u au)
  have w3:∀ w t,(∃ i,p<=i/\w=F (pts i) c)->X c x w t->w=u/\∃ tg,eK=some tg/\t=tg:=by
   rintro w t ⟨i,L,rfl⟩ ⟨_,S,_,hi',_,ht,_,_⟩;by_cases h0:i=p
   · subst h0;rw [show jm code c x (vt code (pts i) c)=some ef by simp [show vt code (pts i) c=u from rfl,jm,k2,k3]] at S;cases S;exact ⟨rfl,w2 hi' ht⟩
   · rw [show jm code c x (F (pts i) c)=none from yX P L h0] at S;cases S
  have w4:∀ w t,X c C w t->Pv w t:=λ w t he=>by
   obtain ⟨_,S,_,hi',_,ht,_,_⟩:=id he
   exact ((hsf w).1 (yG S)).elim (λ e=>by subst e;rw [show jm code c C u=some ef by simp [jm,k0,k1]] at S;cases S;exact Or.inl ⟨rfl,w2 hi' ht⟩) λ J=>Or.inr ⟨J,λ O=>w1 w J O t he⟩
  have w5:∀ w t,X c x w t->Pv w t:=λ w t he=>
   if hc':∃ i,p<=i/\w=F (pts i) c then Or.inl (w3 w t hc' he) else let J:=(k5 w hc').1 (yH he).1;Or.inr ⟨J,λ O=>w0 w J O t he⟩
  have w6:=λ (z:s) huz (hpz:W c z u=some ef) (hkz:ae c z u=ae c R u) (hcz:z (aj u .upper)=ai) (hpa':∀ w' t',X c z w' t'->Pv w' t') (hgz:∀ tg,eK=some tg->∀ g,U g tg<=6*ac->z g=rem g) tg r=>by
   obtain ⟨_,hdt,hin,hgs,h1,h2,_⟩:=heS tg r;have hdt':U v tg=ah:=hdt;have hdu:U u tg<=ah+V:=by have:=N u v tg;have:=I u v;have:=j6;dsimp [u,F,vt] at*;omega
   have hsp:=yM (hgz tg r) h1 h2;exact (⟨⟨ef,hpz,v⁻¹*tg,hin,by dsimp [U] at hdt;rw [ctx.jT,hdt],by rw [qbg];group,by have:=N v u tg;have:=j6;dsimp [u,F,U,V,ah] at*;omega,by dsimp [u,v] at hgs;rw [hgs];exact hkz⟩,λ w' t' hn S=>(hpa' w' t' S).elim (λ z=>(hn z.1).elim) λ z=>by simpa only [vE,or_comm,or_left_comm,or_assoc,ctx.qK] using yE z.2 hdu (yH S).2,qce code huz (by rw [hcz];exact hsp.1) hsp.2⟩:ag c z u tg)
  have w7:∀ tg,eK=some tg->ag c x u tg/\ag c C u tg:=λ tg r=>
   ⟨w6 x k2 (by simp [W,jm,k2,k3]) (by rw [k7 u,if_neg (by simp),add_zero]) (by rw [(ap x u c k2).1,k3]) w5
    (λ t0 h0 g o=>by
     obtain ⟨hl,hdt,_,_,_,_,ha⟩:=heS t0 h0
     rw [P.agr g (λ ⟨i,L,hg'⟩=>by
      rw [mB] at hg';have:=hbus t0 hl;have:=bU g t0;have:=bU (pts i) g;have:=P.ch.qbp le_rfl L
      have:(0:ℤ)<=(i-p)*((code.D/2:ℕ):ℤ):=Int.mul_nonneg (by omega) (Nat.cast_nonneg _);have:=I g t0;have:=I (pts i) g;dsimp [v] at hbp;omega)]
     exact ha g (by have:=N v t0 g;have:=I t0 g;have:=I g v;omega)) tg r,
    w6 C hsd (by simp [W,jm,k0,k1]) (k8 u (Or.inr rfl)) (by rw [(ap C u c hsd).1,k1]) w4
     (λ t0 h0 g o=>by
      obtain ⟨_,hdt,_,_,_,_,ha⟩:=heS t0 h0;rw [hdo g (by rw [mB,not_le];have:=N v g t0;have:=I g t0;dsimp [v] at*;omega)]
      exact ha g (by have:=N v t0 g;rw [I t0 g] at this;have:=I v g;omega)) tg r⟩
  have w8:=λ w J (hn:w∉E u au) i (L:p<=i)=>if h0:i=p then by
   subst h0;rw [mB,not_le] at hn;rw [hJ,hL] at hn;have:=N u v w;have:=I u v;have:=I w v;dsimp [v,u,U,V,ah] at*;omega else hf1 w J i (by omega)
  have w9:=λ g hge=>if ht:eK=some g then by cases r:eK with
   | none=>simp [r] at ht
   | some tg=>simp [r] at ht;subst ht;rw [(ak c x u tg (w7 tg r).1).1,(ak c C u tg (w7 tg r).2).1,(ap x u c k2).1,k3,(ap C u c hsd).1,k1]
   else
    let hh:=λ tg (r:eK=some tg)=>(⟨λ e=>ht (by rw [r,e]),λ e=>hge ⟨p,le_rfl,mB.2 (e▸j7)⟩⟩:g≠ tg/\g≠ Q u);let f1 (z:s) (pz:∀ w t,X c z w t->Pv w t) w t (hm:w∈K1) (hf:X c z w t) w' t' (hw':w'∉K1) (_:B C w' c) (hd':U w' t'<=ah+V):¬vE code w' t' w t:=(pz w t hf).elim (λ ⟨e,_,r,et⟩=>by subst e et;exact yE (λ h=>hw' (Or.inr h)) (by have:=(heS t r).2.1;have:=N u v t;have:=I u v;have:=j6;dsimp [u,F,U,V,ah] at*;omega) hd') λ z=>(hm.elim (k6 w z.1) z.2).elim
    let f2:=λ (z:s) (pz:∀ w t,X c z w t->Pv w t) w t (hm:w∈K1) (hs':ag c z w t)=>(pz w t hs'.1).elim (λ ⟨e,tg,r,et⟩=>e▸et▸hh tg r) λ z=>(hm.elim (k6 w z.1) z.2).elim
    yZ (g:=g) (K0:=al) (K1:=K1) (λ a ha=>by rw [P.agr a ha,hdo a λ av=>ha ⟨p,le_rfl,av⟩]) (λ w O=>by have hn:w≠ u:=λ e=>O (Or.inr (e▸aw _ _));rw [k5 w λ hc'=>O (Or.inl hc'),hsf w];dsimp [u,v] at hn;simp [hn]) (λ w O hd=>by have hn:w≠ u:=λ e=>O (Or.inr (e▸aw _ _));have J:=((hsf w).1 hd).resolve_left hn;rw [yW P J,j2 w J hn]) (λ w O _=>by have hn:w∉E u au:=λ h=>O (Or.inr h);rw [k7 w,if_neg (by simp [hn]),add_zero,k8 w (Or.inl hn)]) (λ w t O hd hd' a ha ⟨i,L,hi'⟩=>yD hd' (w8 w (((hsf w).1 hd).resolve_left λ e=>O (Or.inr (e▸aw _ _))) (λ h=>O (Or.inr h)) i L) ha hi') (f1 x w5) (f1 C w4) (f2 x w5) (f2 C w4) hge
  have z1:=λ (z:s) (hpa':∀ w t,X c z w t->Pv w t) g
   (o:(U g v<=50*ah/\eK≠ some g/\(g≠ Q u\/eK=none))\/∃ i,p+1<=i/\g∈E (pts i) (22*V))=>
   am c z g λ w t O=>(hpa' w t O.1).elim
    (λ ⟨e,_,r,et⟩=>by subst e et;exact o.elim (λ ⟨_,h1,h2⟩=>⟨λ q=>h1 (by rw [r,q]),λ q=>h2.elim (· q) λ hN=>by simp [hN] at r⟩) λ ⟨i,L,hg'⟩=>yQ (hbus t (heS t r).1) j7 L le_rfl hg') λ z=>o.elim (λ ⟨hg',_⟩=>qef (v:=v) (u:=u) (w:=w) (t:=t) (g:=g) (by have:=z.2;rwa [mB,not_le] at this) j6 (yH O.1).2 (by dsimp [U] at hg';rw [ctx.qK];exact hg') le_rfl) λ ⟨i,L,hg'⟩=>yC (yH O.1).2 (by have:=hf1 w z.1 i L;omega) hg'
  have z2 (g:G):r' g=if g∈E v V then ai else T c C g:=if hv:g∈E v V then by simp [r',al,hv,show al g from ⟨p,le_rfl,hv⟩]
   else if hc':al g then by
    obtain ⟨i,L,hg'⟩:=hc';have hi1:p+1<=i:=by by_contra h;exact hv (by dsimp [v];rwa [<-show i=p by omega])
    simp [r',al,show al g from ⟨i,L,hg'⟩,hv];symm;rw [z1 C w4 g (Or.inr ⟨i,hi1,aa _ (by omega) hg'⟩),hdo g hv];exact P.miss i L g (aa _ (by omega) hg')
   else by simp [r',hc',hv]
  have z3:∀ g∈E v V,eK≠ some g:=λ g hv=>j9 g (aa _ (by omega) hv)
  have z4:((E v V).filter λ g=>@decide (T c C g≠ ai) (propDecidable _)).card=code.M+(if eK.isSome then 1 else 0):=by
   have heq:∀ f:s,((E v V).filter λ g=>@decide (f g≠ ai) (propDecidable _)).card=((E v V).filter λ g=>f g≠ ai).card:=λ _=>congrArg card (filter_congr λ _ _=>by simp);rw [heq];cases r:eK with
   | none=>rw [filter_congr (q:=λ g=>C g≠ ai) λ g o=>by simp [z1 C w4 g (Or.inl ⟨j8 g (aa _ (by omega) o),z3 g o,Or.inr r⟩)],hlb];simp
   | some tg=>
    have J:=heS tg r;have hv':T c C (Q u)≠ ai:=by rw [(ak c C u tg (w7 tg r).2).2,hdo tg (by rw [mB,not_le];have:=J.2.1;dsimp [v] at*;omega),J.2.2.2.2.2.2 tg (by dsimp [v] at*;rw [I,J.2.1];omega)];exact J.1
    have hi':(E v V).filter (λ g=>T c C g≠ ai)=insert (Q u) ((E v V).filter λ g=>C g≠ ai):=by
     ext g;simp [mem_filter,mem_insert]
     exact if he:g=Q u then by subst he;exact ⟨λ _=>Or.inl rfl,λ _=>⟨mB.2 j7,hv'⟩⟩
      else let hz (a:g∈E v V):=z1 C w4 g (Or.inl ⟨j8 g (aa _ (by omega) a),z3 g a,Or.inl he⟩);⟨λ q=>Or.inr ⟨q.1,by have:=q.2;rwa [<-hz q.1]⟩,λ h=>h.elim (λ e=>(he e).elim) λ q=>⟨q.1,by have:=q.2;rwa [hz q.1]⟩⟩
    rw [hi',card_insert_of_notMem (by simp [mem_filter];intro _;dsimp [Q,aj];rw [(ap C u c hsd).1,k1]),hlb];simp
  obtain ⟨j0,j1⟩:=qdx (vT:=r') (aE c C hfd).1 (λ g o=>by rw [z2 g,if_neg o]) (λ g o=>by rw [z2 g,if_pos o]) z4
  have hle:ao r'=if eK.isSome then ao R-1 else ao R:=by have:=(aE c C hfd).2;cases eK<;>simp at j1 ⊢<;>dsimp [ao] at*<;>omega
  have hc':=λ w=>yB (a':=r') (rd:=C) (c:=c) (hc w) λ g _ hn=>
   if hc1:al g then by obtain ⟨i,L,hg'⟩:=hc1;exact (hn (by simp [r',al,show al g from ⟨i,L,hg'⟩,hm i L g (aa _ (by omega) hg')])).elim
   else by have hv:g∉E v V:=λ h=>hc1 ⟨p,le_rfl,h⟩;dsimp [r'] at hn;rw [if_neg hc1] at hn;exact if he:T c C g=C g then Or.inr (by rwa [<-hdo g hv,<-he]) else Or.inl he
  have z5:aF (T c x) v/\(Z (T c x) v=Z x v\/∃ yv,Z (T c x) v=(Z x v).vP .upper c yv):=by
   have hxp:=λ g (o:g∈E v (20*V)) (h1:g≠ Q u\/eK=none)=>z1 x w5 g (Or.inl ⟨j8 g (aa _ (by omega) o),j9 g (aa _ (by omega) o),h1⟩)
   cases r:eK with
   | none=>have ha:=λ g o=>hxp g o (Or.inr r);exact ⟨(ay _ _ v ha).2 z8,Or.inl (az _ _ v λ g o=>ha g (aa _ (by omega) o))⟩
   | some tg=>
    rw [r] at w7;set y:=update x (Q u) (x tg);have ha:∀ g∈E v (20*V),T c x g=y g:=λ g o=>if he:g=Q u then by subst he;rw [(ak c x u tg (w7 tg rfl).1).2];simp [y] else by rw [hxp g o (Or.inl he)];simp [y,update_of_ne he]
    obtain ⟨hy,_,_,hdy⟩:=code.qa2 x v c .upper (x tg) z8;exact ⟨(ay _ y v ha).2 ((hy v).2 z8),Or.inr ⟨x tg,by dsimp [Z];rw [az _ y v λ g o=>ha g (aa _ (by omega) o)];exact hdy⟩⟩
  have z6 (i:ℤ) (L:p+1<=i):=by have ha:=λ (g:G) (o:g∈E (pts i) (20*V))=>z1 x w5 g (Or.inr ⟨i,L,aa _ (by omega) o⟩);exact And.intro ((ay _ _ _ ha).2 (P.onCh.2.1 i (by omega))) (az _ _ _ λ g o=>ha g (aa _ (by omega) o))
  have z7:(Z (T c x) v).isHead=true/\(Z (T c x) v).jM=(Z x v).jM/\(Z (T c x) v).jH=(Z x v).jH/\(Z (T c x) v).lower=(Z x v).lower/\(∀ c',(Z (T c x) v).upper.exch c'=(Z x v).upper.exch c')/\(∀ c',c'≠ c->(Z (T c x) v).upper.cargo c'=(Z x v).upper.cargo c'):=by
   rcases z5.2 with e|⟨_,e⟩<;>rw [e]
   · exact ⟨by simpa [Z,v] using P.onCh.2.2.1 p le_rfl,rfl,rfl,rfl,λ _=>rfl,λ _ _=>rfl⟩
   · exact ⟨by simpa [Z,v,Qd.vP] using P.onCh.2.2.1 p le_rfl,rfl,rfl,rfl,λ _=>rfl,λ _ hn=>by simp [Qd.vP,Qp.vP,update_of_ne hn]⟩
  refine ⟨⟨P.ch,⟨P.onCh.1,λ i L=>if h0:i=p then h0▸z5.1 else (z6 i (by omega)).1,
   λ i L=>if h0:i=p then by rw [h0];simpa using z7.1 else by rw [(z6 i (by omega)).2,P.onCh.2.2.1 i L],λ i L=>if h0:i=p then by rw [h0,z7.2.1,P.onCh.2.2.2.1 p le_rfl] else by rw [(z6 i (by omega)).2,P.onCh.2.2.2.1 i L],
   λ i L=>if h0:i=p then by rw [h0,z7.2.2.1,P.onCh.2.2.2.2 p le_rfl] else by rw [(z6 i (by omega)).2,P.onCh.2.2.2.2 i L]⟩,
   j0,λ g o=>by rw [if_neg o];exact w9 g o,
   λ i L g o=>if hc':al g then by rw [if_pos hc'] else by
    have hv:g∉E v V:=λ h=>hc' ⟨p,le_rfl,h⟩;simp [hc',↓reduceIte];rw [z1 C w4 g (if h0:i=p then Or.inl ⟨by subst h0;exact j8 g (aa _ (by omega) o),by subst h0;exact j9 g (aa _ (by omega) o),Or.inl λ e=>hv (mB.2 (e▸j7))⟩ else Or.inr ⟨i,by omega,o⟩),hdo g hv]
    exact P.miss i L g o,λ w O i L=>yS (by omega) hc' O L⟩,
   j0,hle,hc',
   λ m hm=>if h0:0<=m then by dsimp [l];rw [rtU h0,rtU h0,(z6 (p+m) (by omega)).2]
    else by dsimp [l];rw [rtL (by omega),rtL (by omega)];exact if h1:m= -1 then by rw [h1,show p+(-1 - -1)=p by omega];exact z7.2.2.2.1 else congrArg (·.lower) (z6 (p+(-1-m)) (by omega)).2,
   λ _=>by rw [r0,r0,z7.2.2.2.2.1 _],λ _ hn=>by rw [r0,r0,z7.2.2.2.2.2 _ hn],
   λ g o=>if hv:g∈E v V then
    ⟨λ _=>by simp [al,show al g from ⟨p,le_rfl,hv⟩,ai],λ _=>by simp [al,show al g from ⟨p,le_rfl,hv⟩,ai,P.miss p le_rfl g (aa _ (by omega) hv)]⟩
    else by change (eK=some g->r' g=ai)/\(eK≠ some g->r' g=R g);rw [z2 g,if_neg hv];exact ⟨λ ht=>by cases r:eK with | none=>simp [r] at ht | some t0=>simp [r] at ht;subst t0;rw [(ak c C u g (w7 g r).2).1,(ap C u c hsd).1,k1],λ hn=>by rw [z1 C w4 g (Or.inl ⟨o,hn,Or.inl λ e=>hv (mB.2 (e▸j7))⟩),hdo g hv]⟩,
   λ g o=>by
    have hn:¬al g:=λ h=>o (by simp [h]);have hv:g∉E v V:=λ h=>hn ⟨p,le_rfl,h⟩;simp [hn,↓reduceIte] at o;by_cases he:T c C g=C g;· rw [he,hdo g hv] at o;exact Or.inl o
    obtain ⟨w,t,O,ht⟩:∃ w t,ag c C w t/\(g=t\/g=Q w):=by by_contra hno;push Not at hno;exact he (am c C g hno)
    rcases w4 w t O.1 with ⟨e,_,r,et⟩|⟨J,_⟩
    · subst e et;exact ht.elim (λ e=>by subst e;exact (o (by rw [(ak c C u g (w7 g r).2).1,(ap C u c hsd).1,k1])).elim) λ e=>(hv (mB.2 (e▸j7))).elim
    · obtain ⟨q,hq,hl⟩:=code.v3 rem R w c (le_trans (yA (r1:=ac/2) (by omega) (hc w)) (by omega)) J;have:=(yH O.1).2;have:=cL w;rw [mB] at hq
      exact Or.inr ⟨q,hl,by rcases ht with rfl|rfl<;>[have:=N g w q;have:=N (Q w) w q]<;>[have:=I g w;have:=I (Q w) w]<;>omega⟩⟩
 let eF (er:Option (Y × G)) (c:Y) (r:s):fE:= let u:=F (pts p) c;let m:=yJ r c u;er.casesOn ⟨m,0,none⟩ λ pr=>if c=pr.1 then ⟨m,ae c r u,some ((pts p)⁻¹*pr.2)⟩ else ⟨m,0,none⟩
 let pE (er:Option (Y × G)):List Y->(s)->(Y->fE) × (s):=
  List.rec (λ r=>(λ _=>aI an,r)) λ c cs ih r=>
   let ef:=eF er c r;let (es,rf):=ih λ g=>if al g then ai else T c (dE r (pts p) ((pts p)⁻¹*pts (p+1)) c ef) g
   (update es c ef,rf)
 have ye {k:ℕ} (hm0:∀ i,p<=i->∀ g∈E (pts i) (22*V),rem g=ai) (j:Option (Y × G)) (hsp:∀ c0 t,j=some (c0,t)->rem t≠ ai/\U (pts p) t=ah/\(∀ w,B (update rem t ai) w c0↔ B rem w c0)/\(∀ w,B rem w c0->t∉E w ac)) (o:List Y) (r1:s) (hnd:o.Nodup) (hl:k+o.length<=aG) (hf:aD r1) (hc:∀ v,A r1 rem v<=k) (hm1:∀ i,p<=i->∀ g∈E (pts i) (22*V),r1 g=ai) (h5:∀ g,U g (pts p)<=50*ah->∀ c0 t,j=some (c0,t)->c0∈o->r1 g=rem g):
  let (ef,rf):=pE j o r1
  (∀ c∈o,Qi ctx 0 ah (ef c).instr)/\aD rf/\
  ao rf=(if ∃ c0 t,j=some (c0,t)/\c0∈o then ao r1 - 1 else ao r1)/\(∀ v,A rf rem v<=k+o.length)/\(∀ g,U g (pts p)<=50*ah->(∀ c0,j≠ some (c0,g))->rf g=r1 g)/\(∀ g,rf g≠ ai->r1 g≠ ai\/∃ q,rem q≠ ai/\U g q<=ah+2*V)/\
  (∀ x,Qj d r1 pts p x->(∀ c∈o,(l x pts p 0).exch c=ef c/\(l x pts p 0).cargo c=ai)->
   Qj d rf pts p (ad o x)/\∀ m,m≠ 0->l (ad o x) pts p m=l x pts p m):=by
  induction o generalizing r1 k with
  | nil=>exact ⟨by simp,hf,by simp,by simpa using hc,by simp,λ _ h=>Or.inl h,λ _ hs _=>⟨hs,λ _ _=>rfl⟩⟩
  | cons c o ih=>
   have ⟨hcn,hnd'⟩:=List.nodup_cons.1 hnd;let eK:Option G:=j.bind λ q=>if c=q.1 then some q.2 else none;let ef:=eF j c r1
   obtain ⟨P,hmk,heN,heS⟩:(Qi ctx 0 ah ef.instr/\ef.key=yJ r1 c (F (pts p) c)/\(eK=none->ef.instr=none)/\∀ t,eK=some t->rem t≠ ai/\U (pts p) t=ah/\ef.instr=some ((pts p)⁻¹*t)/\ef.guess=ae c r1 (F (pts p) c)/\
    (∀ w,B (update rem t ai) w c↔ B rem w c)/\(∀ w,B rem w c->t∉E w ac)/\(∀ g,U g (pts p)<=50*ah->r1 g=rem g)):=by
    cases h':j with
    | none=>have z:ef=⟨yJ r1 c (F (pts p) c),0,none⟩:=(by dsimp [ef,eF];rw [h']);rw [z];exact ⟨aB _ _,rfl,λ _=>rfl,λ _ h=>by simp [eK,h'] at h⟩
    | some pr=>
     by_cases f:c=pr.1
     · obtain ⟨hl1,R,J,L⟩:=hsp pr.1 pr.2 h'
       have z:ef=⟨yJ r1 c (F (pts p) c),ae c r1 (F (pts p) c),some ((pts p)⁻¹*pr.2)⟩:=(by dsimp [ef,eF];rw [h'];dsimp;rw [if_pos f]);rw [z];exact ⟨aH _ _ _ (Nat.zero_le _) (by rw [ctx.jT];exact R.le),rfl,λ h=>by simp [eK,h',f] at h,λ t ht=>by simp [eK,h',f] at ht;subst ht;exact ⟨hl1,R,rfl,rfl,f.symm▸J,f.symm▸L,λ g hg=>h5 g hg pr.1 pr.2 h' (by simp [f])⟩⟩
     · have z:ef=⟨yJ r1 c (F (pts p) c),0,none⟩:=(by dsimp [ef,eF];rw [h'];dsimp;rw [if_neg f]);rw [z];exact ⟨aB _ _,rfl,λ _=>rfl,λ _ h=>by simp [eK,h',f] at h⟩
   have hto:∀ m:ℤ,RecOk (if m=0 then yb aC c ef else aC):=λ m=>
    if h0:m=0 then by rw [if_pos h0];exact ⟨vI.1,λ c'=>by dsimp [yb];exact if h:c'=c then h▸by rw [update_self];exact P else by rw [update_of_ne h];exact vI.2 c'⟩
    else by rw [if_neg h0];exact vI
   obtain ⟨hs0,O⟩:=qbu hch hf hto hm1 λ w hw i hi=>yS (by simp at hl;omega) hc hw hi;have M:=λ (x:s) hsx J L=>yd (x:=x) (eK:=eK) hsx (by simp at hl;omega) hc hbp hm0 J L hmk heN heS;obtain ⟨S,hf2,hl2,hc2,_,_,_,D,hg2⟩:=M _ hs0 (by dsimp [l];rw [O 0];simp [yb]) (by dsimp [l];rw [O 0];simp [yb,aC,jB,ai,z0]);dsimp at D
   obtain ⟨q1,q2,q3,q4,q5,q6,q7⟩:=ih (k:=k+1) (λ g=>if al g then ai else T c (dE r1 (pts p) ((pts p)⁻¹*pts (p+1)) c ef) g)
    hnd' (by simp at hl ⊢;omega) hf2 hc2 S.miss λ g hg c0 t h' r=>by rw [(D g hg).2 (by simp [eK,h',show c≠ c0 from λ e=>hcn (e▸r)])];exact h5 g hg c0 t h' (by simp [r])
   simp [pE]
   refine ⟨⟨by simpa using P,λ c' f=>by rw [update_of_ne (by rintro rfl;exact hcn f)];exact q1 c' f⟩,
    q2,?_,λ v=>le_trans (q4 v) (by omega),
    λ g hg hn=>by rw [q5 g hg hn,(D g hg).2 λ C=>by cases h':j with | none=>simp [eK,h'] at C | some pr=>
     simp [eK,h'] at C;exact hn pr.1 (C.2▸h')],
    λ g hg=>(q6 g hg).elim (hg2 g) Or.inr,
    λ x hsx J L hxo=>by
     obtain ⟨sx1,_,_,_,sm,se,sc,_,_⟩:=M x hsx J L;obtain ⟨hsf,hmf⟩:=q7 (T c x) sx1 λ c' f=>by have hn:c'≠ c:=(by rintro rfl;exact hcn f);have ⟨a,b⟩:=hxo c' f;simp [update_of_ne hn] at a;exact ⟨(se c').trans a,(sc c' hn).trans b⟩
     exact ⟨hsf,λ m hm=>by change l (ad o (T c x)) pts p m=_;rw [hmf m hm,sm m hm]⟩⟩
   rw [q3,hl2];cases j with
   | none=>simp [eK]
   | some pr=>
    if r:c=pr.1 then
     have hnot:¬∃ c0,(∃ x,pr=(c0,x))/\c0∈o:=λ ⟨_,⟨_,e⟩,hm⟩=>hcn (r▸(congrArg Prod.fst e▸hm));simp [eK,r,hnot];intro h;exact ((h pr.1 pr.2 rfl).1 rfl).elim
    else
     have hiff:(∃ c0,(∃ x,pr=(c0,x))/\c0∈o)↔(∃ c0,(∃ x,pr=(c0,x))/\(c0=c\/c0∈o)):=⟨λ ⟨c0,a,b⟩=>⟨c0,a,Or.inr b⟩,λ ⟨c0,⟨_,e⟩,b⟩=>⟨c0,⟨_,e⟩,b.resolve_left λ ec=>r (ec.symm.trans (congrArg Prod.fst e).symm)⟩⟩;simp [eK,r,hiff]
 exact ⟨λ {x} hs hfar h0k=>by
  have go:∀ (f:List Y) (r1 x1:s) (k:ℕ),k+f.length<=aG->(∀ v,A r1 rem v<=k)->
   Qj d r1 pts p x1->(∀ c:Y,((l x1 pts p 0).exch c).key=0/\((l x1 pts p 0).exch c).instr=none)->
   Qj d (ad f r1) pts p (ad f x1)/\(∀ m,l (ad f x1) pts p m=l x1 pts p m)/\(∀ g,U g (pts p)<=900*V->ad f r1 g=r1 g):=by
   intro f;induction f with
   | nil=>intro _ _ _ _ _ h _;exact ⟨h,λ _=>rfl,λ _ _=>rfl⟩
   | cons c f ih=>
    intro r1 x1 k hl hc h1 hk;obtain ⟨S,P,J,O,M⟩:=ya h1 (by simp at hl;omega) hc hfar (hk c)
    obtain ⟨R,D,L⟩:=ih (T c r1) (T c x1) (k+1) (by simp at hl ⊢;omega) P S
     λ c'=>by have e:=O c';rw [r0] at e ⊢;rw [e];simpa [r0] using hk c'
    exact ⟨R,λ m=>by change l (ad f (T c x1)) pts p m=_;rw [D m,J m],λ g hg=>by change ad f (T c r1) g=_;rw [L g hg,M g hg]⟩
  rw [d.V8,d.V8];exact go d.qba rem x 0 (by rw [d.qbS];omega) (λ _=>by simp [A]) hs h0k,λ hf hm0 er her=>by
  have i:∀ c:Y,c∈d.qba:=λ c=>List.mem_toFinset.1 (by
   rw [eq_univ_of_card d.qba.toFinset (by rw [List.toFinset_card_of_nodup d.qdi,d.qbS];simp)];exact mem_univ c)
  obtain ⟨b,C,j⟩:∃ b:Option (Y × G),(∀ r t,b=some (r,t)->rem t≠ ai/\U (pts p) t=ah/\(∀ w,B (update rem t ai) w r↔ B rem w r)/\(∀ w,B rem w r->t∉E w ac))/\b.map Prod.snd=er:=by
   cases h':er with
   | none=>exact ⟨none,by simp,rfl⟩
   | some t=>
    set r:=(code.qaZ rem t ai).choose;have z:=(code.qaZ rem t ai).choose_spec
    exact ⟨some (r,t),λ _ _ e=>by cases e;exact ⟨(her t h').1,(her t h').2,z.1,z.2⟩,rfl⟩
  have o:=ye (k:=0) hm0 b C d.qba rem d.qdi (by rw [d.qbS];omega) hf (λ _=>by simp [A]) hm0 (λ _ _ _ _ _ _=>rfl)
  refine ⟨(pE b d.qba rem).1,(pE b d.qba rem).2,λ c=>o.1 c (i c),o.2.1,?_,
   λ v=>by have:=o.2.2.2.1 v;rw [d.qbS] at this;simp [zero_add] at this;convert this using 2;ext g;simp [E,V,pE],λ g hg hn=>o.2.2.2.2.1 g hg (λ c' e=>hn (by rw [<-j,e];rfl)),o.2.2.2.2.2.1,
   λ x hsx hx=>by rw [d.V8];exact o.2.2.2.2.2.2 x hsx λ c _=>hx c⟩
  change ao _=_;rw [o.2.2.1,<-j];rcases b with _|⟨_,_⟩<;>simp [i,ao]⟩
lemma Qj.Q9 {d:Qc lay} {rem x:G->Fin n} {pts:ℤ->G} {p:ℤ} {H:ℤ}
 (hs:Qj d rem pts p x) (hbus:∀ q,rem q≠ z0 hn->d.bus q<=H+2*code.R) (hbp:H+code.L<=d.bus (pts p))
 (hfar:∀ q,rem q≠ z0 hn->code.L+1000*code.R< ctx.qH q (pts p))
 (h0k:∀ c:Fin code.C,((qI code x pts p 0).exch c).key=0/\((qI code x pts p 0).exch c).instr=none):
 Qj d (d.Qx rem) pts p (d.Qx x)/\(∀ m,qI code (d.Qx x) pts p m=qI code x pts p m)/\(∀ g,ctx.qH g (pts p)<=900*code.R->d.Qx rem g=rem g):=(S4 hbus hbp hs.ch).1 hs hfar h0k
lemma VM {d:Qc lay} {rem:G->Fin n} {pts:ℤ->G} {p:ℤ} {H:ℤ}
 (hch:Qm d pts p) (hf:Qb hn rem) (hbus:∀ q,rem q≠ z0 hn->d.bus q<=H+2*code.R)
 (hbp:H+code.L<=d.bus (pts p)) (hm0:∀ i,p<=i->∀ g∈ctx.qD (pts i) (22*code.R),rem g=z0 hn)
 (er:Option G) (her:∀ tgt,er=some tgt->rem tgt≠ z0 hn/\ctx.qH (pts p) tgt=code.L):
 ∃ (ef:Fin code.C->Qz G (KM ctx code)) (vT:G->Fin n),
  (∀ c,Qi ctx 0 code.L (ef c).instr)/\Qb hn vT/\qL hn vT=(if er.isSome then qL hn rem-1 else qL hn rem)/\
  (∀ v,((ctx.qD v (10*code.R)).filter λ g=>@decide (vT g≠ rem g) (Classical.propDecidable _)).card<=code.C)/\
  (∀ g,ctx.qH g (pts p)<=50*code.L->er≠ some g->vT g=rem g)/\
  (∀ g,vT g≠ z0 hn->rem g≠ z0 hn\/∃ q,rem q≠ z0 hn/\ctx.qH g q<=code.L+2*code.R)/\
  (∀ x,Qj d rem pts p x->(∀ c,(qI code x pts p 0).exch c=ef c/\(qI code x pts p 0).cargo c=z0 hn)->
   Qj d vT pts p (d.Qx x)/\∀ m,m≠ 0->qI code (d.Qx x) pts p m=qI code x pts p m):=(S4 hbus hbp hch).2 hf hm0 er her
end S45
inductive Qw (G:Type) (keyMod C:ℕ) where|E (ef:Fin C->Qz G keyMod)|P_idle|P_ext (mk mg:Fin keyMod) (q:G)|P_con (mk mg:Fin keyMod) (q:G)
def Ql {G:Type} [Group G] {ctx:Qa G} {n:ℕ} {hn:2<=n} {code:Qn ctx n hn} {lay:Qg ctx code} (d:Qc lay) (m:ℤ):Prop:= if 0<=d.qM then -1<=m else m< code.W
def Qw.nextP {G:Type} {km C:ℕ} (p:ℤ):Qw G km C->ℤ
 | .E _=>p|.P_idle=>p|.P_ext _ _ _=>p-1|.P_con _ _ _=>p+1
def Qw.Ok (act:Qw G (KM ctx code) code.C) (p:ℤ) (pts:ℤ->G):Prop:=match act with|.E ef=>∀ c,Qi ctx 0 code.L (ef c).instr|.P_idle=>True|.P_ext _ _ q=>q=(pts p)⁻¹*pts (p-1)/\code.D/2<=ctx.qH 1 q/\ctx.qH 1 q<=code.D|.P_con _ _ q=>q=(pts (p+1))⁻¹*pts p/\code.D/2<=ctx.qH 1 q/\ctx.qH 1 q<=code.D
def Vu (act:Qw G (KM ctx code) code.C) (x:G->Fin n) (pts:ℤ->G) (p:ℤ):Prop:=let T:=qI code x pts p;let R:=v6 ctx code;match act with|.E ef=>∀ c,(T 0).exch c=ef c/\(T 0).cargo c=z0 hn|.P_idle=>(T 0).jk=none/\(T 1).jk=none|.P_ext mk mg q=>(T 0).jk=some q/\(T 0).v7=mk/\(T 0).vy=mg/\(T 0).jx=true/\(T 1).jk=none|.P_con mk mg q=>T 0=R/\T (-1)=R/\(T 1).jk=some q/\(T 1).v7=mk/\(T 1).vy=mg/\(T 1).jx=false/\(T 2).jk=none
def QN (d:Qc lay) (act:Qw G (KM ctx code) code.C) (x y:G->Fin n) (pts:ℤ->G) (p:ℤ):Prop:=match act with|.E _=>∀ m,m≠ 0->qI code y pts p m=qI code x pts p m|.P_idle=>∀ m,qI code y pts p m=qI code x pts p m|.P_ext _ _ _=>if 0<=d.qM then ∀ m,2<=m->qI code y pts (p-1) m=qI code x pts p (m-1) else ∀ m,m<=-2->qI code y pts (p-1) m=qI code x pts p (m+1)|.P_con _ _ _=>if 0<=d.qM then ∀ m,1<=m->qI code y pts (p+1) m=qI code x pts p (m+1) else ∀ m,m<=-1->qI code y pts (p+1) m=qI code x pts p (m-1)
structure QY (d:Qc lay) (pts:ℤ->G) (rem:G->Fin n) (p:ℤ) where
 act:Qw G (KM ctx code) code.C
 ok:act.Ok p pts
 vT:G->Fin n
 op:(G->Fin n)->(G->Fin n)
 run:∀ x,Qj d rem pts p x->QE code pts p x->Vu act x pts p->
 Qj d vT pts (act.nextP p) (op x)/\QN d act x (op x) pts p
inductive Qk (d:Qc lay) (pts:ℤ->G):(G->Fin n)->ℤ->(G->Fin n)->ℤ->((G->Fin n)->(G->Fin n))->ℕ->Prop where|nil {rem p}:Qk d pts rem p rem p id 0|cons {rem p rem_f p_f F N} (s:QY d pts rem p) (rest:Qk d pts (d.QA s.vT) (s.act.nextP p) rem_f p_f F N):Qk d pts rem p rem_f p_f (F ∘ d.QA ∘ s.op) (N+1)
lemma Qk.qcg {d:Qc lay} {pts:ℤ->G} {rem rem1 rem_f:G->Fin n} {p p₁ p_f:ℤ} {F₁ F:(G->Fin n)->(G->Fin n)} {N N':ℕ}
 (s:QY d pts rem p) (hr:d.QA s.vT=rem1) (hp:s.act.nextP p=p₁) (rest:Qk d pts rem1 p₁ rem_f p_f F N) (hF:F ∘ d.QA ∘ s.op=F₁) (hN:N+1=N'):Qk d pts rem p rem_f p_f F₁ N':=by subst hr hp hF hN;exact Qk.cons s rest
lemma Qk.cast {d:Qc lay} {pts:ℤ->G} {r₁ r₂ r2':G->Fin n} {p₁ p₂ p2':ℤ} {F F':(G->Fin n)->(G->Fin n)} {N N':ℕ}
 (pl:Qk d pts r₁ p₁ r₂ p₂ F N) (hr:r₂=r2') (hp:p₂=p2') (hF:F=F') (hN:N=N'):Qk d pts r₁ p₁ r2' p2' F' N':=by subst hr hp hF hN;exact pl
lemma Qk.trans {d:Qc lay} {pts:ℤ->G} {r₁ r₂ r₃:G->Fin n} {p₁ p₂ p3:ℤ} {F₁ F2:(G->Fin n)->(G->Fin n)} {N₁ N2:ℕ}
 (h₁:Qk d pts r₁ p₁ r₂ p₂ F₁ N₁) (h₂:Qk d pts r₂ p₂ r₃ p3 F2 N2):Qk d pts r₁ p₁ r₃ p3 (F2 ∘ F₁) (N₁+N2):=by
 induction h₁ with|nil=>simpa using h₂|cons s _ ih=>simpa [Function.comp_assoc,Nat.add_right_comm] using Qk.cons s (ih h₂)
private lemma yf {d:Qc lay} {P:ℤ->G} {r1 r2:G->Fin n} {p1 p2:ℤ} {F:(G->Fin n)->(G->Fin n)} {N:ℕ}
 (pl:Qk d P r1 p1 r2 p2 F N):p1-p2<=N:=by
 induction pl with
 | nil=>simp
 | @cons _ p _ _ _ _ s _ ih=>
  have:p-s.act.nextP p<=1:=by cases s.act<;>simp [Qw.nextP]
  push_cast;linarith
private abbrev yg (d:Qc lay) (P:ℤ->G) (p1:ℤ) (a:Qw G (KM ctx code) code.C) (M:ℤ->Vc ctx code):=
 ∃ b:ℤ->Vc ctx code,(∀ m,RecOk (b m))/\((∀ m,¬Ql d m->M m=v6 ctx code)->(∀ m,¬Ql d m->b m=v6 ctx code))/\(0<=d.qM->∀ m:ℤ,code.W<=m->b (m+(a.nextP p1-p1)+d.qM)=M m)/\(d.qM< 0->∀ m:ℤ,m < -1->b (m-(a.nextP p1-p1)+d.qM)=M m)/\(∀ m:ℤ,2<=m->m< code.W->(b m).jk=none)/\(∀ x,(∀ m,Ql d m->qI code x P p1 m=b m)->Vu a x P p1)/\(∀ x y,(∀ m,Ql d m->qI code x P p1 m=b m)->QN d a x y P p1->∀ m,Ql d m->qI code y P (a.nextP p1) (m+d.qM)=M m)
private lemma yh {d:Qc lay} {P:ℤ->G} {p1:ℤ} {a:Qw G (KM ctx code) code.C} (M:ℤ->Vc ctx code) (hM:∀ m,RecOk (M m))
 (k:ℤ) (hk:k<=1) (rc:Vc ctx code) (hr:RecOk rc) (dp:ℤ) (hdp:a.nextP p1=p1+dp) (hdb:-1<=dp/\dp<=1) (hmi:∀ x,let f m:=qI code x P p1 m=if m=k then rc else v6 ctx code;f 0/\f 1/\f (-1)/\f 2->Vu a x P p1)
 (hm0:∀ x y,QN d a x y P p1->(d.qM=10*code.W->∀ m:ℤ,-1<=m->qI code y P (p1+dp) (m+10*code.W)=qI code x P p1 (m+10*code.W+dp))/\
  (d.qM=-(10*code.W)->∀ m:ℤ,m< code.W->qI code y P (p1+dp) (m-10*code.W)=qI code x P p1 (m-10*code.W-dp))):yg d P p1 a M:=by
 have hW:=(cc (code:=code)).2.2.2.2.2.2.2.2.1;have hd:=d.qdo
 have hsW:∀ m:ℤ,-1<=m->m< code.W->Ql d m:=λ m h1 h2=>by simp [Ql];rcases hd with h|h<;>simp [h,hW]<;>omega
 refine ⟨λ m=>if -1<=m/\m< code.W then (if m=k then rc else v6 ctx code) else if 0<=d.qM then M (m-dp-d.qM) else M (m+dp-d.qM),
  λ m=>by dsimp;split_ifs<;>first|exact hr|exact vI|exact hM _,λ hn m hm=>by dsimp;rw [if_neg λ h=>hm (hsW m h.1 h.2)];split_ifs<;>exact hn _ (by simp [Ql] at hm ⊢;rcases hd with h|h<;>simp [h,hW] at hm ⊢<;>omega),λ hs m hm=>by rw [hdp];dsimp;rw [if_neg (by omega),if_pos hs];exact congrArg M (by omega),λ hs m hm=>by rw [hdp];dsimp;rw [if_neg (by omega),if_neg (not_le.2 hs)];exact congrArg M (by omega),λ m h1 h2=>by dsimp;rw [if_pos ⟨by omega,h2⟩,if_neg (by omega)];rfl,λ x hx=>hmi x (by have g:=λ m (a:(-1:ℤ)<=m) (b:m< code.W)=>(by have:=hx m (hsW m a b);dsimp at this;rwa [if_pos ⟨a,b⟩] at this);exact ⟨g 0 (by omega) (by omega),g 1 (by omega) (by omega),g (-1) (by omega) (by omega),g 2 (by omega) (by omega)⟩),
  λ x y hx ho m hm=>by
   rw [hdp];simp [Ql] at hm;rcases hd with h|h
   · have h1:-1<=m:=by rw [h] at hm;rw [if_pos (by omega)] at hm;exact hm
     rw [h,(hm0 x y ho).1 h m h1,hx _ (by simp [Ql,h,hW];omega)];dsimp;rw [if_neg (by omega),if_pos (by omega)];exact congrArg M (by omega)
   · have h1:m< code.W:=by rw [h] at hm;rw [if_neg (by omega)] at hm;exact hm
     rw [h,<-sub_eq_add_neg,(hm0 x y ho).2 h m h1,hx _ (by simp [Ql,h,hW];omega)];dsimp;rw [if_neg (by omega),if_neg (by omega)];exact congrArg M (by omega)⟩
lemma Qk.run {d:Qc lay} {pts:ℤ->G} {rem rem_f:G->Fin n} {p p_f:ℤ} {F:(G->Fin n)->(G->Fin n)} {N:ℕ}
 (pl:Qk d pts rem p rem_f p_f F N) (after:ℤ->Vc ctx code) (ha:∀ m,RecOk (code:=code) (after m)):
 ∃ before:ℤ->Vc ctx code,(∀ m,RecOk (code:=code) (before m))/\
  ((∀ m,¬Ql d m->after m=v6 ctx code)->(∀ m,¬Ql d m->before m=v6 ctx code))/\
  (0<=d.qM->∀ m:ℤ,code.W+N<=m->before (m+(p_f-p)+N*d.qM)=after m)/\
  (d.qM< 0->∀ m:ℤ,m < -1-N->before (m-(p_f-p)+N*d.qM)=after m)/\
  ∀ x,Qj d rem pts p x->(∀ m,Ql d m->qI code x pts p m=before m)->
   Qj d rem_f pts p_f (F x)/\ ∀ m,Ql d m->qI code (F x) pts p_f m=after m:=by
 have hW:=(cc (code:=code)).2.2.2.2.2.2.2.2.1;have hd:=d.qdo;let R:=v6 ctx code
 induction pl with
 | nil=>exact ⟨after,ha,id,λ _ _ _=>by simp,λ _ _ _=>by simp,λ x hs ht=>⟨hs,ht⟩⟩
 | @cons r1 p1 rf1 pf1 F1 N1 s _ ih=>
  obtain ⟨M,hM,hn,hs,ht,hr⟩:=ih
  have i:yg d pts p1 s.act M:=by
   have f:=s.ok
   cases ha':s.act with
   | E ef=>exact yh M hM 0 (by omega) {R with exch:=ef} ⟨vI.1,by simpa [Qw.Ok,ha'] using f⟩ 0 (by simp [Qw.nextP]) (by omega) (λ _ h c=>by simp [h.1,R,jB]) (λ _ _ ho=>⟨λ _ m hm=>by simpa using ho (m+10*code.W) (by omega),λ _ m hm=>by simpa using ho (m-10*code.W) (by omega)⟩)
   | P_idle=>exact yh M hM 0 (by omega) R vI 0 (by simp [Qw.nextP]) (by omega) (λ _ h=>by simp [Vu,h.1,h.2.1,R,jB]) (λ _ _ ho=>⟨λ _ m _=>by simpa using ho (m+10*code.W),λ _ m _=>by simpa using ho (m-10*code.W)⟩)
   | P_ext mk mg q=>exact yh M hM 0 (by omega) {R with jk:=some q,v7:=mk,vy:=mg,jx:=true} (by simp [Qw.Ok,ha'] at f;exact ⟨vu ctx _ _ _ f.2.1 f.2.2,vI.2⟩) (-1) (by simp [Qw.nextP,sub_eq_add_neg]) (by omega) (λ _ h=>by simp [Vu,h.1,h.2.1,R,jB]) (λ _ _ ho=>⟨λ h m hm=>by simp [QN,h] at ho;simpa [sub_eq_add_neg] using ho (m+10*code.W) (by omega),λ h m hm=>by dsimp [QN] at ho;rw [h,if_neg (by omega)] at ho;simpa [sub_eq_add_neg] using ho (m-10*code.W) (by omega)⟩)
   | P_con mk mg q=>exact yh M hM 1 (by omega) {R with jk:=some q,v7:=mk,vy:=mg,jx:=false} (by simp [Qw.Ok,ha'] at f;exact ⟨vu ctx _ _ _ f.2.1 f.2.2,vI.2⟩) 1 rfl (by omega) (λ _ h=>by simp [Vu,h.1,h.2.1,h.2.2.1,h.2.2.2,R,jB]) (λ _ _ ho=>⟨λ h m hm=>by simp [QN,h] at ho;simpa using ho (m+10*code.W) (by omega),λ h m hm=>by dsimp [QN] at ho;rw [h,if_neg (by omega)] at ho;simpa [sub_eq_add_neg] using ho (m-10*code.W) (by omega)⟩)
  obtain ⟨b,hb,D,C,z,r,o,j⟩:=i;have hpd:=yf ‹Qk d pts _ _ _ _ _ _›
  refine ⟨b,hb,λ h=>D (hn h),
   λ h m hm=>by have:d.qM=10*code.W:=(by rcases hd with e|e<;>omega);rw [show m+(pf1-p1)+((N1+1:ℕ):ℤ)*d.qM=(m+(pf1-s.act.nextP p1)+N1*d.qM)+(s.act.nextP p1-p1)+d.qM by push_cast;ring,C h _ (by push_cast at hm;nlinarith),hs h m (by push_cast at hm;omega)],λ h m hm=>by have:d.qM=-(10*code.W):=(by rcases hd with e|e<;>omega);rw [show m-(pf1-p1)+((N1+1:ℕ):ℤ)*d.qM=(m-(pf1-s.act.nextP p1)+N1*d.qM)-(s.act.nextP p1-p1)+d.qM by push_cast;ring,z h _ (by push_cast at hm;nlinarith),ht h m (by push_cast at hm;omega)],
   λ x h hx=>by obtain ⟨s1,o1⟩:=s.run x h (λ m h1 h2=>by rw [hx m (by simp [Ql];rcases hd with e|e<;>simp [e,hW]<;>omega)];exact r m h1 h2) (o x hx);obtain ⟨s2,t2⟩:=s1.qbG;exact hr (d.QA (s.op x)) s2 λ m hm=>by rw [t2 m];exact j x (s.op x) hx o1 m hm⟩
section
open Function Set Finset Nat Int Qk Qw Qc
private lemma fS {y:G->Fin n}{w:G}(h:code.qA y w):code.jE y w:=code.jS _ _ h
private lemma mB {u v:G}{r:ℕ}:u∈ctx.qD v r↔ ctx.qH v u<=r:=ctx.qO v u r
private lemma dC (u v:G):ctx.qH u v=ctx.qH v u:=ctx.qK u v
private lemma iS {α:Type*}(f:α->α)(k:ℕ)(x:α):f^[k + 1] x=f^[k] (f x):=iterate_succ_apply f k x
private lemma iS' {α:Type*}(f:α->α)(k:ℕ)(x:α):f^[k + 1] x=f (f^[k] x):=iterate_succ_apply' f k x
private lemma pL {y:G->Fin n}(h:Qb hn y):Qb hn (lay.P y)/\qL hn (lay.P y)=qL hn y:=lay.Qr y h
private lemma sF (d:Qc lay)(y:G->Fin n)(w:G):code.qA (d.QA y) w↔ code.qA y w:=d.Vs y w
private lemma sD (d:Qc lay)(y:G->Fin n)(w:G):code.jE (d.QA y) w↔ code.jE y w:=d.QU y w
private lemma iI {α:Type*}{f g:α->α}(h:∀x,g (f x)=x):∀k x,g^[k] (f^[k] x)=x:=fun k=>by
 induction k with | zero=>exact fun _=>rfl|succ k ih=>exact fun x=>by rw[iS',iS,ih,h]
private lemma iF {α:Type*}{f g:α->α}(h:∀x,f (g x)=x){T r:ℕ}(hr:r<=T)(x:α):f^[r] (g^[T] x)=g^[T-r] x:=by
 calc f^[r] (g^[T] x)=f^[r] (g^[r] (g^[T-r] x)):=by rw[← iterate_add_apply,add_sub_of_le hr]
 _=g^[T-r] x:=iI h r _
lemma qdB {D:ℕ}(hDe:2 ∣ D):
 ∀(m gap:ℕ),m*(D/2)<=gap->gap<=m*D->∃st:List ℕ,st.length=m/\(∀s∈st,D/2<=s/\s<=D)/\st.sum=gap:=by
 have:=Nat.mul_div_cancel' hDe;intro m;induction m with
|zero=>intro g h1 h2;exact⟨[],rfl,by simp,by simp at h1 h2 ⊢;omega⟩
|succ m ih=>
  intro g h1 h2;rw[add_mul,one_mul] at h1 h2;set s:=min D (g-m*(D/2));have⟨r,hl,hr,hs⟩:=ih (g-s) (by dsimp[s];omega) (by have:=mul_le_mul_left m (show D/2<=D by omega);dsimp[s];omega);exact⟨s::r,by simp[hl],fun a ha=>(List.mem_cons.1 ha).elim (fun e=>e▸⟨by dsimp[s];omega,by dsimp[s];omega⟩) (hr a),by simp[hs];omega⟩
private lemma qcl (htor:∀g:G,IsOfFinOrder g)(aut:QI ctx n hn)(lay:Qg ctx code):
 ∃db:ℕ->ℕ,∀rem:G->Fin n,Qb hn rem->∃P:ℕ,0< P/\(qc4 lay).step^[P] rem=rem/\
 ∀t g,((qc4 lay).step^[t] rem) g≠ z0 hn->∃q,rem q≠ z0 hn/\ctx.qH g q<=db (qL hn rem):=by
 have⟨db,hdb⟩:=aut.qcu htor lay.F lay.Qt lay.qel lay.Q8 lay.VK
  lay.V6 lay.V1 lay.Qad lay.V7 lay.VN lay.Vi lay.VH lay.Vw
 exact⟨db,fun rem hf=>by rw[show (qc4 lay).step=lay.F from funext qbP];exact hdb rem hf⟩
private lemma qdE (htor:∀g:G,IsOfFinOrder g)(aut:QI ctx n hn)(lay:Qg ctx code):
 ∃db:ℕ->ℕ,∀rem:G->Fin n,Qb hn rem->∃P:ℕ,0< P/\(vQ lay).step^[P] rem=rem/\
 ∀t g,((vQ lay).step^[t] rem) g≠ z0 hn->∃q,rem q≠ z0 hn/\ctx.qH g q<=db (qL hn rem):=by
 have⟨db,hdb⟩:=qcl htor aut lay;have hF:(qc4 lay).step=lay.F:=funext qbP;have hc:∀t x,(vQ lay).step^[t] x=lay.E (lay.Qt^[t] (lay.QQ x)):=fun t=>by
  induction t with
 |zero=>exact fun x=>(lay.Va x).symm
 |succ t ih=>intro x;rw[iS',ih,iS',
    show (vQ lay).step _=lay.QG ((lay.P∘lay.QG)^[code.K] (lay.QQ _)) from (qcI lay.QG lay.P code.K _).symm,
    lay.VD,lay.QZ];exact (lay.Va _).symm
 refine⟨fun m=>db m+2*(code.L+2*code.R),fun rem hf=>?_⟩;have⟨he,hlc⟩:=(vQ lay).VW rem hf;have⟨P,hP,hp,hbd⟩:=hdb (lay.QQ rem) he;rw[hF] at hp hbd;have hpi:lay.Qt^[P] (lay.QQ rem)=lay.QQ rem:=by
  calc lay.Qt^[P] (lay.QQ rem)=lay.Qt^[P] (lay.F^[P] (lay.QQ rem)):=by rw[hp]
  _=lay.QQ rem:=iI lay.Q8 P _
 refine⟨P,hP,by rw[hc,hpi,lay.Va],fun t g hg=>?_⟩
 rw[hc] at hg;set z:=lay.Qt^[t] (lay.QQ rem);have⟨q1,h1,d1⟩:=if h:lay.E z g≠ z g then lay.Q3 h else ⟨g,by rwa[not_not.1 h] at hg,by rw[ctx.vf];omega⟩;have⟨r,hr⟩:=qay lay.Q8 hP hp t
 have⟨q2,h2,d2⟩:=hbd r q1 (hr▸h1);change ctx.qH q1 q2<=db (qL hn ((vQ lay).Qx rem)) at d2;rw[hlc] at d2;have⟨q3,h3,d3⟩:=if h:lay.QQ rem q2≠ rem q2 then lay.QP h else ⟨q2,by rwa[not_not.1 h] at h2,by rw[ctx.vf];omega⟩
 exact⟨q3,h3,by have:=ctx.qJ g q1 q2;have:=ctx.qJ g q2 q3;dsimp;omega⟩
private lemma Qc.vq (d:Qc lay)(u v:G):d.bus u<=d.bus v+ctx.qH u v:=by have:=d.vO u v;omega
private lemma Qc.qa1 (d:Qc lay)(u v:G):d.bus u<=d.bus v+ctx.qH v u:=by have:=d.vO u v;rw[dC] at this;omega
omit [Group G] in
private lemma qat (S:Finset G)(bus:G->ℤ):∀g∈S,bus g<=S.fold max 0 bus:=fun g hg=>by
 induction S using Finset.induction_on with
|empty=>cases hg
|insert a s ha ih=>rw[fold_insert ha];exact (Finset.mem_insert.1 hg).elim (fun e=>e▸le_max_left _ _) (fun h=>(ih h).trans (le_max_right _ _))
omit [Group G] in
private lemma qeo (S:Finset G)(bus:G->ℤ):∀g∈S,S.fold min 0 bus<=bus g:=fun g hg=>by
 induction S using Finset.induction_on with
|empty=>cases hg
|insert a s ha ih=>rw[fold_insert ha];exact (Finset.mem_insert.1 hg).elim (fun e=>e▸min_le_left _ _) (fun h=>(min_le_right _ _).trans (ih h))
private lemma rM {d:Qc lay}{pts:ℤ->G}{p q:ℤ}(h:Qm d pts p)(hpq:p<=q):Qm d pts q:=
 ⟨fun i hi=>h.step_lo i (by omega),fun i hi=>h.step_hi i (by omega),fun i hi=>h.h_step i (by omega)⟩
private lemma sB {d:Qc lay}{pts:ℤ->G}{p q i:ℤ}{v:G}{B:ℤ}
 (h:Qm d pts p) (hpq:p<=q) (hqi:q<=i) (hv:d.bus v<=B) (hq:B+50*code.D< d.bus (pts q)):50*code.D< ctx.qH v (pts i):=by
 have:=h.qbp hpq hqi;have:=mul_nonneg (show (0:ℤ)<=i-q by omega) (cast_nonneg (code.D/2));exact qcz (d:=d) (by push_cast;linarith)
private lemma bZ {d:Qc lay}{pts:ℤ->G}{p q i:ℤ}{rad:ℕ}{y:G->Fin n}{B:ℤ}
 (h:Qm d pts p) (hpq:p<=q) (hqi:q<=i) (hy:∀g,y g≠ z0 hn->d.bus g<=B) (hq:B+rad< d.bus (pts q)):
 ∀g∈ctx.qD (pts i) rad,y g=z0 hn:=fun g hg=>by
 by_contra hne;have:=hy g hne;rw[mB] at hg;have:=d.vq (pts i) g;have:=h.qbp hpq hqi
 have:=mul_nonneg (show (0:ℤ)<=i-q by omega) (cast_nonneg (code.D/2));have:(ctx.qH (pts i) g:ℤ)<=rad:=by exact_mod_cast hg
 linarith
private lemma nC {d:Qc lay}{pts:ℤ->G}{p:ℤ}{g:G}{B:ℤ}(h:Qm d pts p)(hv:d.bus g<=B)(hq:B+code.R< d.bus (pts p)):
 ¬qaV code pts p g:=fun ⟨i,hi,hg⟩=>by
 rw[mB] at hg;have:=d.vq (pts i) g;have:=h.qbp le_rfl hi
 have:=mul_nonneg (show (0:ℤ)<=i-p by omega) (cast_nonneg (code.D/2));have:(ctx.qH (pts i) g:ℤ)<=code.R:=by exact_mod_cast hg
 linarith
private lemma bO {d:Qc lay}{pts:ℤ->G}{q:ℤ}(h:Qm d pts q):
 code.D/2<=ctx.qH 1 ((pts (q+1))⁻¹*pts q)/\ctx.qH 1 ((pts (q+1))⁻¹*pts q)<=code.D:=by
 rw[ctx.jT,dC];exact⟨h.step_lo q le_rfl,h.step_hi q le_rfl⟩
private lemma sC {d:Qc lay}{z:G->Fin n}{g:G}(h:d.QA z g≠ z g):∃w,code.qA z w/\g∈ctx.qD w code.R:=by
 by_contra hn;push Not at hn;exact h (d.Vo z g hn)
private lemma qaX {d:Qc lay}{rem:G->Fin n}{H:ℤ}(hnext:∀g,d.step rem g≠ z0 hn->d.bus g<=H)(j:ℕ)(hj:j<=code.K):
 let y:=d.QD^[j] (d.QA (d.Qx rem))
 (∀w,code.jE y w->d.bus w<=H+code.R+(code.K-j:ℕ)*code.D)/\(∀g,y g≠ z0 hn->d.bus g<=H+2*code.R+(code.K-j:ℕ)*code.D):=by
 have hR:=(cc (code:=code)).2.1;have go:∀(k:ℕ) (z:G->Fin n),(∀g,d.QD^[k] z g≠ z0 hn->d.bus g<=H)->
  (∀w,code.jE z w->d.bus w<=H+code.R+k*code.D)/\(∀g,z g≠ z0 hn->d.bus g<=H+2*code.R+k*code.D):=fun k=>by
  induction k with
 |zero=>
   intro z hz;refine⟨fun w hw=>?_,fun g hg=>by have:=hz g hg;simp;omega⟩
   have⟨q,hq,hl⟩:=code.jO z z w (by simp) hw;rw[mB] at hq;have:=hz q hl;have:=d.vO w q;simp;omega
 |succ k ih=>
   intro z hz;have⟨hs,hl⟩:=ih (d.QD z) (by simpa[iS] using hz);have hk:((k+1:ℕ):ℤ)*code.D=(k:ℤ)*code.D+code.D:=by push_cast;ring
   refine⟨fun w hw=>?_,fun g hg=>?_⟩
   · have⟨w',hw',hd⟩:=d.VX hw;have:=hs w' hw';have:=d.vO w w';linarith
   · rcases d.VY hg with h1|⟨w',hw',hd⟩
     · have:=hl g h1;linarith
     · have:=hs w' hw';have:=d.vq g w';have:(ctx.qH g w':ℤ)<=code.D+code.R:=by exact_mod_cast hd
       linarith
 exact go (code.K-j) _ fun g h=>hnext g (by rwa[step,show code.K=(code.K-j)+j by omega,iterate_add_apply])
private lemma Q5 {d:Qc lay}{y:G->Fin n}{B:ℤ}(hs:∀w,code.jE y w->d.bus w<=B){w:G}(hw:code.jE (lay.P y) w):
 d.bus w<=B+code.D:=by
 by_cases ho:code.jE y w
 · have:=hs w ho;omega
 · obtain⟨f,_,hf⟩:=QR {w} (fun u hu=>by simp at hu;subst hu;exact⟨hw,ho⟩)
   have⟨hp,_,hd⟩:=hf w (by simp);have:=hs (f w) (fS (vx code hp));have:=d.vO w (f w);rw[dC] at this;omega
private lemma pC {y:G->Fin n}{g:G}(hg:lay.P y g≠ z0 hn)(hc:lay.P y g≠ y g):∃w,code.qA (lay.P y) w/\g∈ctx.qD w code.R:=by
 have⟨v,w0,sv,vw⟩:=lay.QC hc;rcases vw with h1|h2
 · exact⟨v,Vg sv,h1⟩
 · rcases sv.2.1 with he|hct
   · exact⟨w0,VP sv he,h2⟩
   · exfalso;apply hg;rw[lay.Qq y v w0 sv g (Or.inr h2)]
     classical simp[qQ,show ¬qU code y v w0 from fun h=>jV code h hct,hct,↓reduceIte]
     exact code.jX _ _ _ h2
private noncomputable def P0 {d:Qc lay}{pts:ℤ->G}{y:G->Fin n}{q:ℤ}(hc:Qm d pts q)
 (hl:∀v,code.qA y v->d.bus v<=d.bus (pts q)+10*code.J)
 (hm:∀v w,code.qA y v->ctx.qH v w<=code.D->∀i,q<=i->50*code.D< ctx.qH w (pts i))
 (hs:∀v,code.qA (lay.P y) v->∀i,q+1<=i->50*code.D< ctx.qH v (pts i)):QY d pts y q:=
 ⟨.P_con 0 (js code y (pts (q+1))) ((pts (q+1))⁻¹*pts q),⟨rfl,bO hc⟩,lay.P y,lay.P,fun _ x cl mi=>
  let h:=x.qbT cl hl hm hs mi.1 mi.2.1 mi.2.2.1 mi.2.2.2.2.2.1 mi.2.2.2.1 mi.2.2.2.2.1 mi.2.2.2.2.2.2
  ⟨h.1,by simp only[QN];split_ifs;exact h.2.2.1;exact h.2.2.2⟩⟩
private lemma qdk {d:Qc lay}{rem:G->Fin n}{pts:ℤ->G}{p H:ℤ}(hch:Qm d pts p)
 (hcur:∀g,rem g≠ z0 hn->d.bus g<=H) (hnext:∀g,d.step rem g≠ z0 hn->d.bus g<=H)
 (hbp:∀j,j<=code.K->H+code.L+(code.K-j:ℕ)*code.D<=d.bus (pts (p+(code.K-j:ℕ))))
 (hbp_E:H+code.L+1001*code.R<=d.bus (pts (p+code.K))):
 Qk d pts rem (p+code.K) (d.step rem) p d.step (code.K+1):=by
 have⟨_,_,hR0,_,_,hRD,hL,hJ,_,_⟩:=cc (code:=code)
 let FB:=code.qA;let Mo:=d.QD;let Po:=lay.P;let hE:QY d pts rem (p+code.K):=⟨.E fun _=>qas G (KM ctx code),fun _=>jY ctx _ _,d.Qx rem,d.Qx,
  fun _ x _ mi=>by have h:=x.Q9 (H:=H) (fun q hq=>by have:=hcur q hq;omega) (by omega) (fun q hq=>qcz (d:=d) (by have:=hcur q hq;omega)) (fun c=>by rw[(mi c).1];exact⟨rfl,rfl⟩);exact⟨h.1,fun m _=>h.2.1 m⟩⟩
 let Y (j:ℕ):=Mo^[j] (d.QA (d.Qx rem));have hP:∀j,j<=code.K->Qk d pts (Y j) (p+(code.K-j:ℕ)) (d.step rem) p (Mo^[code.K-j]) (code.K-j):=fun j h=>by
  induction hr:code.K-j generalizing j with
 |zero=>
   have:j=code.K:=by omega
   subst this;simpa[step] using nil
 |succ r ih=>
   set y:=Y j;set q:ℤ:=p+(code.K-j-1:ℕ);have h1:q+1=p+(code.K-j:ℕ):=(by omega);have he:q=p+(code.K-(j+1):ℕ):=(by omega);have⟨sj,lj⟩:=qaX hnext j (by omega);have⟨sj1,_⟩:=qaX hnext (j+1) (by omega);have cq:=rM hch (show p<=q by omega);let st:QY d pts y (q+1):=⟨.P_ext 0 (js code y (pts (q+1))) ((pts (q+1))⁻¹*pts q),
    ⟨by congr 2;omega,bO cq⟩,Po y,Po,fun _ x cl mi=>by
     have bq:H+code.L+(code.K-(j+1):ℕ)*code.D<=d.bus (pts q):=by simpa[q,he] using hbp (j+1) (by omega)
     have KD:((code.K-j:ℕ):ℤ)*code.D=((code.K-(j+1):ℕ):ℤ)*code.D+code.D:=by rw[show code.K-j=code.K-(j+1)+1 by omega];push_cast;ring
     have lw:∀v,FB y v->d.bus v<=d.bus (pts q)+10*code.J:=fun v hv=>by have:=sj v (fS hv);nlinarith
     have mw:∀v w,FB y v->ctx.qH v w<=code.D->∀i,q<=i->50*code.D< ctx.qH w (pts i):=fun v w hv dw i hi=>
      sB cq le_rfl hi (by have:=sj v (fS hv);have:=d.qa1 w v;have:(ctx.qH v w:ℤ)<=code.D:=(by exact_mod_cast dw);exact show d.bus w<=H+code.R+(code.K-j:ℕ)*code.D+code.D by linarith)
       (by have:(100*code.R:ℤ)< code.D:=cast_lt.2 hRD;have:(code.L:ℤ)=100*code.D:=(by exact_mod_cast hL);linarith)
     have sp:∀v,FB (Po y) v->∀i,q<=i->50*code.D< ctx.qH v (pts i):=fun v hv i hi=>
      sB cq le_rfl hi (sj1 v (by rw[iS'];exact (sD d _ v).2 (fS hv))) (by omega)
     have m0:=bZ cq le_rfl le_rfl lj (by omega:_+(22*code.R:ℕ)< d.bus (pts q));have⟨x',_,_,_,a,c⟩:=x.qd0 cq cl lw mw sp m0 mi.2.2.2.2 mi.1 mi.2.2.2.1 mi.2.1 mi.2.2.1;refine⟨by show Qj d (Po y) pts (q+1-1) _;simpa using x',?_⟩;simp only[QN];split_ifs<;>intro m hm<;>simpa[show q+1-1=q by omega] using (by first|exact a m hm|exact c m hm)⟩
   have rs:Qk d pts (d.QA st.vT) (st.act.nextP (q+1)) (d.step rem) p (Mo^[r]) r:=by
    simpa[st,nextP,he,y,Y,Mo,iS',QD,show code.K-(j+1)=r by omega] using ih (j+1) (by omega) (by omega)
   have:=qcg st rfl rfl rs (by funext z;simp[comp_apply,st];change Mo^[r] (Mo z)=Mo^[r + 1] z;rw[← iS Mo]) rfl;rwa[h1,hr] at this
 exact qcg hE rfl rfl (by simpa[hE,Y,nextP] using hP 0 (zero_le _)) (by funext z;simp[hE,Mo,step]) rfl
private structure QX (d:Qc lay)(pts:ℤ->G)(p0 H0:ℤ)(m t:ℕ)(rem:G->Fin n):Prop where
 fin:Qb hn rem
 lc:qL hn rem=m
 qcH:∀g,rem g≠ z0 hn->d.bus g<=if t=0 then H0 else H0+(t*code.K*code.D:ℕ)+2*code.R
 qdU:1<=t->∀q,rem q≠ z0 hn->H0+(t*code.K*code.D:ℕ)-code.D/2< d.bus q->
  ∃w,code.qA rem w/\d.bus w<=H0+(t*code.K*code.D:ℕ)+code.R/\q∈ctx.qD w code.R
private def HB (d:Qc lay)(rem:G->Fin n)(Ht:ℤ):Set G:={w|code.qA rem w/\Ht-(code.D/3:ℤ)<=d.bus w}
private lemma BF {d:Qc lay}{rem:G->Fin n}{Ht:ℤ}(hf:Qb hn rem):(HB d rem Ht).Finite:=
 (hf.biUnion fun q _=>(ctx.qD q code.r).finite_toSet).subset fun w ⟨hw,_⟩=>by
  have⟨q,hq,hl⟩:=code.jO rem rem w (by simp) (fS hw);exact mem_biUnion hl (by simpa[ctx.qa5])
private lemma BS (d:Qc lay)(z:G->Fin n)(H:ℤ):HB d (d.QA z) H=HB d z H:=by ext w;simp[HB,d.Vs]
private lemma hC {d:Qc lay}{z y:G->Fin n}{T:Set G}{Hz Hy:ℤ}{f:G->G}(hT:T.Finite)(hs:HB d y Hy⊆T)
 (hf:∀u∈HB d z Hz,code.qA y (f u)/\ctx.qH (f u) u<=code.D) (hi:InjOn f (HB d z Hz)) (hD:Hy+code.D<=Hz):
 (HB d z Hz).ncard<=T.ncard/\∀e∈T,(∀u∈HB d z Hz,f u≠ e)->(HB d z Hz).ncard< T.ncard:=by
 have hm:f '' HB d z Hz⊆T:=fun _ ⟨u,hu,e⟩=>by subst e;exact hs ⟨(hf u hu).1,by have:=d.vq u (f u);have:=hu.2;have:=(hf u hu).2;rw[dC] at this;omega⟩
 refine⟨by rw[← InjOn.ncard_image hi];exact ncard_le_ncard hm hT,fun e he hn=>?_⟩
 rw[← InjOn.ncard_image hi];exact ncard_lt_ncard (Set.ssubset_iff_subset_ne.2 ⟨hm,fun eq=>by have⟨u,hu,fu⟩:=eq.symm▸he;exact hn u hu fu⟩) hT
private def LC (d:Qc lay)(Ht:ℤ)(j:ℕ)(y:G->Fin n):Prop:=
 ∀g,y g≠ z0 hn->d.bus g<=Ht+code.L+4*code.R\/d.bus g<=Ht+j*code.D-code.D/2\/∃w,code.qA y w/\d.bus w<=Ht+code.R+j*code.D/\g∈ctx.qD w code.R
private lemma qcc {d:Qc lay}{pts:ℤ->G}{p0 H0:ℤ}{m t:ℕ}{rem:G->Fin n}
 (hch:Qm d pts p0) (hbp:∀i:ℕ,i<=(t+1)*code.K->H0+code.L+i*code.D<=d.bus (pts (p0+i)))
 (hinv:QX d pts p0 H0 m t rem) (er:Option G)
 (her:∀tgt,er=some tgt->t=0/\rem tgt≠ z0 hn/\ctx.qH (pts (p0+t*code.K)) tgt=code.L):
 ∃(vT:G->Fin n) (F:(G->Fin n)->(G->Fin n)),
 Qk d pts rem (p0+t*code.K) vT (p0+(t+1)*code.K) F (code.K+1)/\
 QX d pts p0 H0 (if er.isSome then m-1 else m) (t+1) vT/\
 (let trig:=∃q,rem q≠ z0 hn/\ctx.qH q (pts (p0+t*code.K))<=code.L+1000*code.R
  F=d.step/\(¬er.isSome->¬trig->vT=d.step rem)/\
  (1<=t->(HB d vT (H0+((t+1)*code.K*code.D:ℕ))).ncard<=(HB d rem (H0+(t*code.K*code.D:ℕ))).ncard)/\
  (1<=t->trig->(HB d vT (H0+((t+1)*code.K*code.D:ℕ))).ncard<(HB d rem (H0+(t*code.K*code.D:ℕ))).ncard)):=by
 classical
 have⟨hr,_,_,_,_,RD,hL,hJ,_,hK⟩:=cc (code:=code);have:(100*code.R:ℤ)< code.D:=cast_lt.2 RD;have:(code.L:ℤ)=100*code.D:=(by exact_mod_cast hL);have:(2:ℤ)*(code.D/2:ℕ)=code.D:=(by exact_mod_cast d2_eq (code:=code));have:(code.D:ℤ)=10^6*code.R:=(by exact_mod_cast code.hD);let Z:=z0 hn;let bA1:=d.qa1;let bS1:=d.vO;let dT:=ctx.qJ;let bA:=d.vq;let sL:=d.VF;let E0:=d.Qx;let So:=d.QA;let Mo:=d.QD;let Po:=lay.P;let d0:=v6 ctx code;let FB:=code.qA;let SD:=code.jE;let FL:=Qb (G:=G) hn;set pt:ℤ:=p0+t*code.K;set Ht:ℤ:=H0+(t*code.K*code.D:ℕ);set H1:ℤ:=H0+((t+1)*code.K*code.D:ℕ);set m':ℕ:=if er.isSome then m-1 else m;set tg:Prop:=∃q,rem q≠ Z/\ctx.qH q (pts pt)<=code.L+1000*code.R;have br:∀q,rem q≠ Z->d.bus q<=Ht+2*code.R:=fun q hq=>by have:=hinv.qcH q hq;by_cases h0:t=0<;>simp[h0,Ht] at this ⊢<;>omega
 have hbp':∀i,i<=code.K->Ht+code.L+i*code.D<=d.bus (pts (pt+i)):=fun i h=>by
  have:=hbp (t*code.K+i) (by rw[add_mul,one_mul];omega);rw[show p0+(t*code.K+i:ℕ)=pt+i by push_cast [pt];ring] at this;push_cast [Ht] at *;linarith
 have b0:Ht+code.L<=d.bus (pts pt):=by simpa using hbp' 0 (zero_le _)
 have cP:=rM hch (show p0<=pt by dsimp[pt];have:(0:ℤ)<=(t:ℤ)*code.K:=(by positivity);omega);have m0:∀i,pt<=i->∀g∈ctx.qD (pts i) (22*code.R),rem g=Z:=fun i hi=>bZ cP le_rfl hi br (by omega:_+(22*code.R:ℕ)< d.bus (pts pt));have⟨rE,sE,Er,Ep,Ef,El,Ec,Cg,Ea,Eo,Eqq⟩:(∃(rE:G->Fin n) (sE:QY d pts rem pt),
  sE.vT=rE/\sE.act.nextP pt=pt/\FL rE/\qL hn rE=m'/\
  (∀v,((ctx.qD v (10*code.R)).filter fun g=>@decide (rE g≠ rem g) (Classical.propDecidable _)).card<=code.C)/\
  (∀g,rE g≠ Z->rem g≠ Z\/∃q,rem q≠ Z/\ctx.qH g q<=code.L+2*code.R)/\
  (∀g,ctx.qH g (pts pt)<=900*code.R->rE g=rem g)/\sE.op=E0/\(¬er.isSome->¬tg->rE=E0 rem)):=by
  by_cases hq:¬er.isSome/\¬tg
  · have hf:∀q,rem q≠ Z->code.L+1000*code.R< ctx.qH q (pts pt):=fun q h=>not_le.1 fun n=>hq.2 ⟨q,h,n⟩
    exact⟨E0 rem,⟨.E fun _=>qas G (KM ctx code),fun _=>jY ctx _ _,E0 rem,E0,
     fun _ x _ mi=>let h:=x.Q9 (H:=Ht) br (by omega) hf (fun c=>by rw[(mi c).1];exact⟨rfl,rfl⟩);⟨h.1,fun m _=>h.2.1 m⟩⟩,
     rfl,rfl,(d.VW rem hinv.fin).1,by rw[(d.VW rem hinv.fin).2,hinv.lc];cases er<;>simp[m'] at hq ⊢,d.V0 rem,
     fun g hg=>if he:E0 rem g=rem g then Or.inl (he▸hg) else Or.inr (let ⟨q,a,_⟩:=d.Vv he;⟨q,a,by omega⟩),
     fun g hg=>by by_contra hn;have⟨q,a,_⟩:=d.Vv hn;have:=hf q a;have:=dT q g (pts pt);rw[dC q g] at this;omega,
     rfl,fun _ _=>rfl⟩
  · have⟨ef,rE,hok,hfr,hlc,hct,hag,hcg,hrn⟩:=VM cP hinv.fin br (by omega) m0 er (fun tgt h=>let ⟨_,a,c⟩:=her tgt h;⟨a,c⟩)
    exact⟨rE,⟨.E ef,hok,rE,E0,fun _ x _ mi=>hrn _ x mi⟩,rfl,rfl,hfr,by rw[hlc,hinv.lc],hct,hcg,
     fun g hg=>hag g (by omega) fun he=>by have⟨_,a,c⟩:=her g he;have:=br g a;have:=bA (pts pt) g;rw[dC] at c;omega,
     rfl,fun h1 h2=>(hq ⟨h1,h2⟩).elim⟩
 have Eb:∀g,rE g≠ Z->d.bus g<=Ht+code.L+4*code.R:=fun g hg=>(Cg g hg).elim (fun h=>by have:=br g h;omega)
  (fun ⟨q,a,_⟩=>by have:=br q a;have:=bS1 g q;omega)
 have Pr:∀w,SD rE w->∃q,q∈ctx.qD w code.r/\rem q≠ Z:=fun w hw=>code.jO rem rE w
  (le_trans (card_le_card fun g hg=>by simp[mem_filter,mB] at hg ⊢;exact⟨by omega,Ne.symm hg.2⟩) (le_trans (Ec w) (by omega))) hw
 have Rg:1<=t->∀w,SD rE w->Ht-(code.D/3:ℤ)<=d.bus w->∃u,FB rem u/\d.bus u<=Ht+code.R/\w=u:=fun ht w hw bw=>by
  have⟨q,hq,hl⟩:=Pr w hw;rw[mB] at hq;have⟨u,fu,bu,qu⟩:=hinv.qdU ht q hl (by have:=bS1 w q;omega);exact⟨u,fu,bu,code.vZ rem rE u w fu (le_trans (card_le_card fun g hg=>by simp[mem_filter] at hg ⊢;exact⟨hg.1,Ne.symm hg.2⟩) (Ec u))
   (by rw[mB] at qu ⊢;have:=dT u q w;rw[dC q w] at this;omega) hw⟩
 have SE:∀w,SD rE w->d.bus w<=Ht+code.R:=fun w hw=>by
  by_cases h0:t=0
  · have⟨q,hq,hl⟩:=Pr w hw;rw[mB] at hq;have:=hinv.qcH q hl;simp[h0,Ht] at this ⊢;have:=bS1 w q;omega
  · by_cases hl:d.bus w<=Ht-(code.D/3:ℤ);· omega
    · have⟨u,_,bu,e⟩:=Rg (by omega) w hw (not_le.1 hl).le;exact e▸bu
 have HE:1<=t->HB d rE Ht⊆HB d rem Ht:=fun ht w ⟨hw,bw⟩=>let ⟨u,fu,_,e⟩:=Rg ht w (fS hw) bw;⟨e▸fu,bw⟩;set y0:=So rE;have Sf:=(sL rE Ef).1;have Sl:qL hn y0=m':=by rw[(sL rE Ef).2,El]
 have Ss:∀w,SD y0 w->d.bus w<=Ht+code.R:=fun w hw=>SE w ((sD d rE w).1 hw);have Sb:∀g,y0 g≠ Z->d.bus g<=Ht+code.L+4*code.R:=fun g hg=>if he:y0 g=rE g then Eb g (he▸hg)
  else by have⟨v,hv,gv⟩:=sC he;rw[mB] at gv;have:=SE v (fS hv);have:=bA g v;rw[dC] at gv;omega
 have L0:∀v,FB y0 v->d.bus v<=d.bus (pts pt)+10*code.J:=fun v hv=>by have:=Ss v (fS hv);omega
 have M0:∀v w,FB y0 v->ctx.qH v w<=code.D->∀i,pt<=i->50*code.D< ctx.qH w (pts i):=fun v w hv _ i hi=>
  sB cP le_rfl hi (by have:=Ss v (fS hv);have:=bA1 w v;exact show d.bus w<=Ht+code.R+code.D by omega) (by omega)
 have Sp:∀z:G->Fin n,(∀w,SD z w->d.bus w<=Ht+code.R+code.D)->∀v,FB z v->∀i,pt+1<=i->50*code.D< ctx.qH v (pts i):=
  fun _ hz v hv i hi=>sB cP (show pt<=pt+1 by omega) hi (hz v (fS hv)) (by have:=hbp' 1 (by omega);simp at this;omega)
 have⟨y1,s0,r0,p00,f1,l1,o0,q00,cs,n0⟩:(∃(y1:G->Fin n) (s0:QY d pts y0 pt),
  s0.vT=y1/\s0.act.nextP pt=pt+1/\FL y1/\qL hn y1=m'/\s0.op=Po/\(¬er.isSome->¬tg->y1=Po y0)/\
  (∀g,y1 g≠ Z->y0 g≠ Z\/∃u,FB y1 u/\g∈ctx.qD u code.R)/\
  (∀S:Finset G,(∀u∈S,SD y1 u/\¬SD y0 u)->∃f,InjOn f S/\∀u∈S,FB y0 (f u)/\(tg->f u∉ctx.qD (pts (pt+1)) code.J)/\ctx.qH (f u) u<=code.D)):=by
  by_cases hq:¬er.isSome/\¬tg
  · exact⟨Po y0,P0 cP L0 M0 (Sp _ fun _=>Q5 Ss),rfl,rfl,(pL Sf).1,
     by rw[(pL Sf).2,Sl],rfl,fun _ _=>rfl,
     fun g h=>if he:Po y0 g=y0 g then Or.inl (he▸h) else Or.inr (pC h he),
     fun S hS=>let ⟨f,hi,hf⟩:=QR S hS;⟨f,hi,fun u hu=>let ⟨hp,_,hd⟩:=hf u hu;⟨vx code hp,fun h=>(hq.2 h).elim,hd⟩⟩⟩
  · set y1:=qc0 lay y0 pts pt;have dp:=bO cP
    have tk:∀k:ℤ,RecOk (code:=code) (if k=1 then {d0 with jk:=some ((pts (pt+1))⁻¹*pts pt),v7:=qaY y0 (pts (pt+1)),vy:=js code y0 (pts (pt+1))} else d0):=
     fun k=>by if h1:k=1 then rw[if_pos h1];exact⟨vu ctx _ _ _ dp.1 dp.2,vI.2⟩ else rw[if_neg h1];exact vI
    have my:∀i,pt<=i->∀g∈ctx.qD (pts i) (22*code.R),y0 g=Z:=fun i hi g gi=>by
     by_contra hne
     have sg:y0 g=rE g:=d.Vo rE g fun v hv gv=>by
      rw[mB] at gi gv;have:=sB cP le_rfl hi (SE v (fS hv)) (by omega);have:=dT (pts i) g v;rw[dC (pts i) v,dC g v] at *;omega
     rw[sg] at hne
     by_cases h9:ctx.qH g (pts pt)<=900*code.R
     · rw[Ea g h9] at hne;exact hne (m0 i hi g gi)
     · exact hne (bZ cP (show pt<=pt+1 by omega) (by by_contra h;rw[show i=pt by omega,mB,dC] at gi;exact h9 (by omega)) Eb (by have:=hbp' 1 (by omega);simp at this;omega) g gi)
    have⟨hs0,hr0⟩:=qbu cP Sf tk my fun v hv i hi=>sB cP le_rfl hi (Ss v (fS hv)) (by omega);have b00:∀v,FB y0 v->d.bus v<=Ht+code.R:=fun v hv=>Ss v (fS hv)
    let mkS {x:G->Fin n}(s:Qj d y0 pts pt x) (cl:QE code pts pt x):=s.qc6 cl b00 (by omega:Ht+code.R+80*code.D<=d.bus (pts pt)) L0 M0
    have so:=mkS hs0 (fun k h1 h2=>by rw[hr0 k];simp[show (k:ℤ)≠ 1 by omega,d0,jB]) (by rw[hr0 0];simp[d0,v6]) (by rw[hr0 (-1)];simp[d0,v6]) (by rw[hr0 1];simp) (by rw[hr0 1];simp[d0,jB]) (by rw[hr0 1];simp) (by rw[hr0 1];simp) (by rw[hr0 2];simp[d0,jB]);exact⟨y1,⟨.P_con (qaY y0 (pts (pt+1))) (js code y0 (pts (pt+1))) ((pts (pt+1))⁻¹*pts pt),⟨rfl,dp⟩,y1,Po,
     fun _ x cl mi=>let h:=mkS x cl mi.1 mi.2.1 mi.2.2.1 mi.2.2.2.2.2.1 mi.2.2.2.1 mi.2.2.2.2.1 mi.2.2.2.2.2.2;⟨h.1,by simp only[QN];split_ifs;exact h.2.2.2.2.1;exact h.2.2.2.2.2.1⟩⟩,
     rfl,rfl,so.2.1,by rw[so.2.2.1,Sl],rfl,fun h1 h2=>(hq ⟨h1,h2⟩).elim,so.2.2.2.2.2.2.1,
     fun S hS=>let ⟨f,hi,hf⟩:=so.2.2.2.2.2.2.2 S hS;⟨f,hi,fun u hu=>let ⟨hp,hj,hd⟩:=hf u hu;⟨hp,fun _=>hj,hd⟩⟩⟩
 have y1s:∀w,SD y1 w->d.bus w<=Ht+code.R+code.D:=fun w hw=>if ho:SD y0 w then by have:=Ss w ho;omega
  else by have⟨f,_,hf⟩:=n0 {w} (fun u hu=>by simp at hu;subst hu;exact⟨hw,ho⟩);have⟨fb,_,hd⟩:=hf w (by simp);have:=Ss (f w) (fS fb);have:=bS1 w (f w);rw[dC] at hd;omega
 have hf1:=BF (d:=d) (Ht:=Ht+code.D) f1;have c0:∀ht:1<=t,(HB d y1 (Ht+code.D)).ncard<=(HB d rem Ht).ncard/\(tg->(HB d y1 (Ht+code.D)).ncard<(HB d rem Ht).ncard):=fun ht=>by
  have⟨f,hi,hf⟩:=n0 hf1.toFinset fun u hu=>let h:=hf1.mem_toFinset.1 hu;⟨fS h.1,fun hs=>by have:=Ss u hs;have:=h.2;omega⟩;have hc:=hC (BF (d:=d) (Ht:=Ht) hinv.fin) (fun w ⟨hw,hb⟩=>HE ht ⟨(sF d rE w).1 hw,hb⟩)
   (fun u hu=>let ⟨hp,_,hd⟩:=hf u (hf1.mem_toFinset.2 hu);⟨hp,hd⟩) (fun u hu v hv e=>hi (hf1.mem_toFinset.2 hu) (hf1.mem_toFinset.2 hv) e) le_rfl
  refine⟨hc.1,fun tr=>?_⟩;have⟨q0,hq0,hd0⟩:=tr;have qb:Ht-(code.D/2:ℤ)< d.bus q0:=by have:=bA1 (pts pt) q0;omega
  have⟨w0,fw0,_,qw⟩:=hinv.qdU ht q0 hq0 qb;have wi:w0∈HB d rem Ht:=⟨fw0,by rw[mB] at qw;have:=bA q0 w0;have:=bA1 (pts pt) q0;rw[dC] at qw;omega⟩;have wJ:w0∈ctx.qD (pts (pt+1)) code.J:=by
   rw[mB] at qw ⊢;have:=dT (pts (pt+1)) (pts pt) q0;have:=dT (pts (pt+1)) q0 w0
   have:=cP.step_hi pt le_rfl;rw[dC (pts (pt+1)) (pts pt),dC (pts pt) q0] at *;rw[dC q0 w0] at *;rw[hJ,hL];omega
  exact hc.2 w0 wi fun u hu e=>(hf u (hf1.mem_toFinset.2 hu)).2.1 tr (e▸wJ)
 have S1:LC d Ht 1 (So y1):=fun g hg=>if hs:So y1 g=y1 g then
  if hh:Ht+code.L+4*code.R< d.bus g then (cs g (hs▸hg)).elim (fun a=>absurd (Sb g a) (not_le.2 hh))
   (fun ⟨w,a,c⟩=>Or.inr (Or.inr ⟨w,(sF d _ w).2 a,by simpa using y1s w (fS a),c⟩)) else Or.inl (not_lt.1 hh)
  else let ⟨w,a,c⟩:=sC hs;Or.inr (Or.inr ⟨w,(sF d _ w).2 a,by simpa using y1s w (fS a),c⟩)
 have Ps:∀j,1<=j->j<=code.K->∀yj:G->Fin n,FL yj->qL hn yj=m'->(∀w,SD yj w->d.bus w<=Ht+code.R+j*code.D)->LC d Ht j yj->
  (1<=t->(HB d yj (Ht+j*code.D)).ncard<=(HB d rem Ht).ncard)->(1<=t->tg->(HB d yj (Ht+j*code.D)).ncard<(HB d rem Ht).ncard)->
  ∃(vT:G->Fin n) (F:(G->Fin n)->(G->Fin n)),Qk d pts yj (pt+j) vT (pt+code.K) F (code.K-j)/\
  FL vT/\qL hn vT=m'/\LC d Ht code.K vT/\F=Mo^[code.K-j]/\
  (yj=Mo^[j-1] (So y1)->¬er.isSome->¬tg->vT=Mo^[code.K-j] yj)/\
  (1<=t->(HB d vT H1).ncard<=(HB d rem Ht).ncard)/\(1<=t->tg->(HB d vT H1).ncard<(HB d rem Ht).ncard):=fun j hj1 hjk=>by
  induction hr:code.K-j generalizing j with
 |zero=>
   have:j=code.K:=by omega
   subst this;intro yj fr lc _ lv le lt;have He:Ht+(code.K*code.D:ℕ)=H1:=by dsimp[Ht,H1];ring
   exact⟨yj,id,nil,fr,lc,lv,rfl,fun _ _ _=>rfl,fun ht=>by rw[← He];exact le ht,fun ht tr=>by rw[← He];exact lt ht tr⟩
 |succ r ih=>
   intro yj fr lc sy lv le lt;have cj:=rM cP (show pt<=pt+j by omega);have lw:∀v,FB yj v->d.bus v<=d.bus (pts (pt+j))+10*code.J:=fun v hv=>by have:=sy v (fS hv);have:=hbp' j (by omega);omega
   have mw:∀v w,FB yj v->ctx.qH v w<=code.D->∀i,pt+j<=i->50*code.D< ctx.qH w (pts i):=fun v w hv _ i hi=>
    sB cj le_rfl hi (by have:=sy v (fS hv);have:=bA1 w v;exact show d.bus w<=Ht+code.R+j*code.D+code.D by omega) (by have:=hbp' j (by omega);omega)
   have jd:((j+1:ℕ):ℤ)*code.D=(j:ℤ)*code.D+code.D:=by push_cast;ring
   have sy':∀w,SD (Po yj) w->d.bus w<=Ht+code.R+(j+1:ℕ)*code.D:=fun w hw=>by have:=Q5 sy hw;linarith
   have sp:∀v,FB (Po yj) v->∀i,pt+j+1<=i->50*code.D< ctx.qH v (pts i):=fun v hv i hi=>
    sB cP (show pt<=pt+(j+1:ℕ) by omega) (by omega) (sy' v (fS hv)) (by have:=hbp' (j+1) (by omega);linarith)
   let st:=P0 cj lw mw sp;set y1':=So (Po yj);have cS:(HB d y1' (Ht+(j+1:ℕ)*code.D)).ncard<=(HB d yj (Ht+j*code.D)).ncard:=by
    have fp:=BF (d:=d) (Ht:=Ht+(j+1:ℕ)*code.D) (pL (lay:=lay) fr).1;have⟨f,hi,hf⟩:=QR fp.toFinset fun u hu=>let h:=fp.mem_toFinset.1 hu;⟨fS h.1,fun hs=>by have:=sy u hs;have:=h.2;linarith [show 3*((code.D:ℤ)/3)<=code.D by omega]⟩;rw[BS];exact (hC (BF fr) (fun _ h=>h) (fun u hu=>let ⟨hp,_,hd⟩:=hf u (fp.mem_toFinset.2 hu);⟨vx code hp,hd⟩)
     (fun u hu v hv e=>hi (fp.mem_toFinset.2 hu) (fp.mem_toFinset.2 hv) e) (by linarith)).1
   have lv1:LC d Ht (j+1) y1':=fun g hg=>by
    by_cases h1:Ht+code.L+4*code.R< d.bus g
    · by_cases h2:Ht+(j+1:ℕ)*code.D-code.D/2< d.bus g
      · right;right;have⟨w,fw,gw⟩:∃w,FB (Po yj) w/\g∈ctx.qD w code.R:=
         if hs:y1' g=Po yj g then pC (by dsimp[Po] at hs;exact hs▸hg) fun he=>by
          rcases lv g ((hs.trans he)▸hg) with a|c|⟨w,_,bw,gw⟩
          · linarith
          · linarith
          · rw[mB] at gw;have:=bA g w;rw[dC] at gw;linarith [Int.ofNat_le.2 gw,show 2*((code.D:ℤ)/2)<=code.D by omega]
         else sC hs
        exact⟨w,(sF d _ w).2 fw,sy' w (fS fw),gw⟩
      · exact Or.inr (Or.inl (not_lt.1 h2))
    · exact Or.inl (not_lt.1 h1)
   have⟨r',F',p',fr',lc',lv',qF,qR,le',lt'⟩:=ih (j+1) (by omega) (by omega) (by omega) y1'
    (sL _ (pL fr).1).1 (by rw[(sL _ (pL fr).1).2,(pL fr).2,lc])
    (fun w hw=>sy' w ((sD d _ w).1 hw)) lv1 (fun ht=>cS.trans (le ht)) (fun ht tr=>lt_of_le_of_lt cS (lt ht tr))
   refine⟨r',F'∘So∘Po,qcg st rfl (by simp[st,P0,nextP,add_assoc]) p' rfl (by omega),fr',lc',lv',
    by rw[qF];funext z;simp[comp_apply];change Mo^[r] (Mo z)=Mo^[r + 1] z;rw[← iS Mo],
    fun hy a c=>by have hy':y1'=Mo^[j] (So y1):=(by change Mo yj=_;rw[hy,show j=(j-1)+1 by omega];exact (iS' Mo (j-1) (So y1)).symm);rw[qR hy' a c];change Mo^[r] (Mo yj)=Mo^[r + 1] yj;rw[← iS Mo],le',lt'⟩
 have⟨r',F',p',fr',lc',lv',qF,qR,le',lt'⟩:=Ps 1 le_rfl (by omega) (So y1) (sL y1 f1).1
  (by rw[(sL y1 f1).2,l1]) (fun w h=>by simpa using y1s w ((sD d y1 w).1 h)) S1
  (fun ht=>by rw[BS,show Ht+(1:ℕ)*code.D=Ht+code.D by simp];exact (c0 ht).1)
  (fun ht tr=>by rw[BS,show Ht+(1:ℕ)*code.D=Ht+code.D by simp];exact (c0 ht).2 tr)
 have He:H1=Ht+(code.K*code.D:ℕ):=by dsimp[Ht,H1];ring
 have Ll:Ht+code.L+4*code.R< H1-code.D/2:=by rw[He,hK,hL];omega
 refine⟨r',F'∘So∘s0.op∘So∘sE.op,
  (qcg sE (by rw[Er]) Ep (qcg s0 (by rw[r0]) (by rw[p00];push_cast;rfl) p' rfl (by omega)) rfl rfl).cast rfl (by dsimp[pt];ring) (by funext z;rfl) rfl,
  ⟨fr',lc',fun g hg=>by
   have E1:H0+(↑t+1)*↑code.K*↑code.D=H1:=(by dsimp[H1]);have:(0:ℤ)<=code.D/2:=(by omega);push_cast at He;simp[↓reduceIte,E1];rcases lv' g hg with a|c|⟨w,_,bw,gw⟩
   · linarith
   · linarith
   · rw[mB] at gw;have:=bA g w;rw[dC] at gw;linarith [Int.ofNat_le.2 gw],
   fun _ q hq hi=>let ⟨w,a,c,e⟩:=((lv' q hq).resolve_left (not_le.2 (lt_trans Ll hi))).resolve_left (not_le.2 (by dsimp[Ht,H1] at hi ⊢;linarith));⟨w,a,by dsimp[Ht,H1] at c ⊢;linarith,e⟩⟩,
  by rw[qF,o0,Eo];funext z;change Mo^[code.K-1] (So (Po (So (E0 z))))=d.QD^[code.K] (d.QA (E0 z));rw[show Mo^[code.K-1] (So (Po _))=d.QD^[code.K-1] (d.QD _) from rfl,← iS d.QD,show code.K-1+1=code.K by omega],
  fun a c=>by rw[qR rfl a c,q00 a c,show y0=So (E0 rem) from congrArg So (Eqq a c),step,show code.K=(code.K-1)+1 by omega,iS];rfl,
  le',lt'⟩
private lemma qdD {d:Qc lay}{pts:ℤ->G}{p0 H0:ℤ}{m:ℕ}
 (hch:Qm d pts p0) (hbp:∀i:ℕ,H0+code.L+i*code.D<=d.bus (pts (p0+i))):
 ∀(t:ℕ) (rem:G->Fin n),1<=t->QX d pts p0 H0 m t rem->
 ∃(dt:ℕ) (rem_f:G->Fin n) (F:(G->Fin n)->(G->Fin n)),F=(d.step^[dt])/\
 Qk d pts rem (p0+t*code.K) rem_f (p0+(t+dt)*code.K) F (dt*(code.K+1))/\
 QX d pts p0 H0 m (t+dt) rem_f/\
 (∀s,¬∃q,(d.step^[s] rem_f) q≠ z0 hn/\ctx.qH q (pts (p0+(t+dt+s)*code.K))<=code.L+1000*code.R):=by
 let H (t:ℕ):ℤ:=H0+(t*code.K*code.D:ℕ);let tg (t:ℕ) (r:G->Fin n):Prop:=∃q,r q≠ z0 hn/\ctx.qH q (pts (p0+t*code.K))<=code.L+1000*code.R;let Q (t:ℕ) (rem:G->Fin n):Prop:=∃(dt:ℕ) (rf:G->Fin n) (F:(G->Fin n)->(G->Fin n)),
  F=d.step^[dt]/\Qk d pts rem (p0+t*code.K) rf (p0+(t+dt)*code.K) F (dt*(code.K+1))/\
  QX d pts p0 H0 m (t+dt) rf/\∀s,¬tg (t+dt+s) (d.step^[s] rf)
 have go:∀(c t:ℕ) (rem:G->Fin n),1<=t->QX d pts p0 H0 m t rem->(HB d rem (H t)).ncard<=c->Q t rem:=fun c=>by
  induction c using Nat.strongRecOn with
 |ind c ih=>
   intro t rem ht hi hl
   by_cases hv:∀s,¬tg (t+s) (d.step^[s] rem)
   · exact⟨0,rem,id,rfl,by simpa using nil,by simpa using hi,by simpa using hv⟩
   · push Not at hv;classical
     let s:=Nat.find hv;have hs:=Nat.find_spec hv
     have hq:∀r≤ s,∃F:(G->Fin n)->(G->Fin n),F=d.step^[r]/\
      Qk d pts rem (p0+t*code.K) (d.step^[r] rem) (p0+(t+r)*code.K) F (r*(code.K+1))/\
      QX d pts p0 H0 m (t+r) (d.step^[r] rem)/\(HB d (d.step^[r] rem) (H (t+r))).ncard<=c:=fun r=>by
      induction r with
     |zero=>exact fun _=>⟨id,rfl,by simpa using nil,by simpa using hi,by simpa using hl⟩
     |succ r ir=>
       intro hr;have⟨Fr,hFr,pr,hr',cr⟩:=ir (by omega);have⟨_,F',p',i',hm⟩:=qcc hch (fun i _=>hbp i) hr' none (by simp);have re:=hm.2.1 (by simp) (by simpa[tg,Nat.add_assoc] using Nat.find_min hv (show r< s by omega));refine⟨F'∘Fr,by rw[hm.1,hFr];funext z;simp[iS'],
       (pr.trans p').cast (by rw[re,iS']) (by push_cast;ring) rfl (by ring),
       by rw[re,← iS' d.step r rem] at i';rwa[show t+r+1=t+(r+1) by omega] at i',
       le_trans (by rw[re,← iS' d.step r rem] at hm;have h:=hm.2.2.1 (by omega);rwa[show t+r+1=t+(r+1) by omega] at h) cr⟩
     have⟨Fs,hFs,ps,hs',cs⟩:=hq s le_rfl;have⟨r1,F1,p1,i1,m1⟩:=qcc hch (fun i _=>hbp i) hs' none (by simp);have⟨dt,rf,F2,hF2,p2,i2,n2⟩:=ih _ (lt_of_lt_of_le (by simpa[tg,H,Nat.add_assoc] using m1.2.2.2 (by omega) (by simpa[tg,Nat.add_assoc] using hs)) cs)
      (t+s+1) r1 (by omega) (by simpa[Nat.add_assoc] using i1) le_rfl
     exact⟨s+1+dt,rf,F2∘F1∘Fs,
      by rw[hF2,m1.1,hFs];funext z;change (d.step^[dt]) (d.step ((d.step^[s]) z))=(d.step^[s + 1 + dt]) z;rw[← iS' d.step s z,← iterate_add_apply];congr 1;omega,
      ((ps.trans p1).trans p2).cast rfl (by push_cast;ring) (by funext z;rfl) (by ring),
      by rwa[show t+s+1+dt=t+(s+1+dt) by omega] at i2,
      fun s'=>by simpa[tg,Nat.add_assoc] using n2 s'⟩
 exact fun t rem ht hi=>go _ t rem ht hi le_rfl
end
private def Qs (d:Qc lay) (c:ℤ→ G) (p₁:ℤ) (r₁:G→ Fin n) (p₂:ℤ) (r₂:G→ Fin n) (T:ℕ) (M:ℤ):Prop:=∀ (a:ℤ→ Vc ctx code),(∀ m,RecOk (code:=code) (a m))→∃ (b:ℤ→ Vc ctx code),(∀ m,RecOk (code:=code) (b m))∧((∀ m,¬ Ql d m→ a m=v6 ctx code)→(∀ m,¬ Ql d m→ b m=v6 ctx code))∧ p₁-p₂≤(T:ℤ)*code.K∧(0≤ d.qM→∀ m:ℤ,code.W+T*(code.K+1)≤ m→ b (m+(p₂-p₁)+T*(code.K+1)*d.qM)=a m)∧(d.qM< 0→∀ m:ℤ,m< -1-T*(code.K+1)→ b (m-(p₂-p₁)+T*(code.K+1)*d.qM)=a m)∧∀ x,Qj d r₁ c p₁ x→(∀ m,Ql d m→ qI code x c p₁ m=b m)→ Qj d r₂ c p₂ (d.step^[T] x)∧(∀ m,Ql d m→ qI code (d.step^[T] x) c p₂ m=a m)∧(∀ t≤ T,∀ g,(d.step^[t] x) g≠ z0 hn→ M≤ d.bus g)
private lemma imr {a b c:ℤ} (h:a≤ b) (hc:0≤ c):a*c≤ b*c:=Int.mul_le_mul_of_nonneg_right h hc
private lemma cB:(100*code.R:ℤ)< code.D∧(code.L:ℤ)=100*code.D∧(0:ℤ)≤ code.R∧(0:ℤ)≤ code.D∧(10*code.r:ℤ)< code.R∧(1:ℤ)≤ code.W∧(4:ℤ)≤ code.K:=by have ⟨_,hR,_,_,_,hRD,hL,_,hW,hK⟩:=cc (code:=code);exact ⟨Nat.cast_lt.2 hRD,by exact_mod_cast hL,Nat.cast_nonneg _,Nat.cast_nonneg _,Nat.cast_lt.2 hR,by rw[hW];norm_num,by rw[hK];norm_num⟩
private lemma fbs {z:G→ Fin n} {v:G} (h:code.qA z v):code.jE z v:=code.jS _ _ h
private lemma sdE {d:Qc lay}:(0≤ d.qM→ d.qM=10*code.W)∧(d.qM< 0→ d.qM= -(10*code.W)):=
 have w1:=(cB (code:=code)).2.2.2.2.2.1;⟨fun h=>by rcases d.qdo with e|e;exact e;linarith,fun h=>by rcases d.qdo with e|e;linarith;exact e⟩
private lemma rbg {d:Qc lay} {c:ℤ→ G} {p a b:ℤ} (hc:Qm d c p) (ha:p≤ a) (e:a≤ b) :d.bus (c a)≤ d.bus (c b):=by linarith[hc.qbp ha e,Int.mul_nonneg (show 0≤ b-a by omega) (Nat.cast_nonneg (code.D/2))]
private lemma rcm {d:Qc lay} {a:ℤ→ G} {p q:ℤ} (hc:Qm d a p) (b:p≤ q):Qm d a q:=
 ⟨fun i hi=>hc.step_lo i (by omega),fun i hi=>hc.step_hi i (by omega),fun i hi=>hc.h_step i (by omega)⟩
private lemma cil {d:Qc lay} {a:ℤ→ G} {p i j:ℤ} {g:G} {r:ℕ} (hc:Qm d a p) (hj:p≤ j) (hg:g ∈ ctx.qD (a i) r) (b:d.bus g< d.bus (a j)-r):i< j:=by by_contra h;rw[ctx.qO] at hg;linarith[d.vq (a i) g,rbg hc hj (by omega:j≤ i)]
private lemma qbl {d:Qc lay} {rem x:G→ Fin n} {a:ℤ→ G} {p:ℤ} {M:ℤ} (hs:Qj d rem a p x) (hr:∀ g,rem g≠ z0 hn→ M≤ d.bus g) (hc:M≤ d.bus (a p)-code.R) :∀ g,x g≠ z0 hn→ M≤ d.bus g:=fun g hg=>by
 by_cases b:qaV code a p g;{obtain ⟨i,hi,c⟩:=b;rw[ctx.qO] at c;linarith[d.vq (a i) g,rbg hs.ch le_rfl hi]};{rw[hs.agr g b] at hg;exact hr g hg}
private lemma v4 (d:Qc lay) (a i:ℤ):d.bus (vz d a i)=a+i*code.D:=by simp only[vz,d.qec]
private lemma mp {α:Type*} (f:α→α) (z:α) {P:ℕ} (hper:f^[P] z=z) (t:ℕ):f^[t%P] z=f^[t] z:=by
 have hq:∀ q,f^[q*P] z=z:=fun q=>by induction q with | zero=>simp | succ q ih=>rw[Nat.succ_mul,iterate_add_apply,hper,ih]
 conv_rhs=>rw[← Nat.div_add_mod t P,Nat.mul_comm,Nat.add_comm,iterate_add_apply,hq]
private lemma beq {a b:V3 ctx code} (h1:a.isHead=b.isHead) (h2:a.jM=b.jM) (h3:a.jH=b.jH) (h4:a.upper=b.upper) (h5:a.lower=b.lower):a=b:=by cases a;cases b;cases h1;cases h2;cases h3;cases h4;cases h5;rfl
private lemma iS7 (d:Qc lay):Qh ctx d.step (code.C*lay.qdO+lay.qdC+code.K*(lay.qeL+lay.qdC)):=by
 have hac:∀ cs:List (Fin code.C),Qh ctx (qW code lay.Qf cs) (cs.length*lay.qdO):=fun cs=>by
  induction cs with
  | nil=>intro x y g h;exact h g (by simpa using ctx.vr g 0)
  | cons c cs ih=>exact (by simp;ring:(c :: cs).length*lay.qdO=cs.length*lay.qdO+lay.qdO) ▸ vb ih (lay.Vy c)
 have hE:Qh ctx d.Qx (code.C*lay.qdO):=by rw[show d.Qx=qW code lay.Qf d.qba from funext d.V8,← d.qbS];exact hac d.qba
 exact (by ring:code.K*(lay.qdC+lay.qeL)+(lay.qdC+code.C*lay.qdO)=code.C*lay.qdO+lay.qdC+code.K*(lay.qeL+lay.qdC)) ▸
  vb (vX (vb d.Qac lay.V5) code.K) (vb d.Qac hE)
private lemma qfc {d:Qc lay} {b:ℤ→ G} {p:ℤ} {r:G→ Fin n} {M:ℤ} (hr:∀ g,r g≠ z0 hn→ M≤ d.bus g) (hc:M≤ d.bus (b p)-code.R):Qs d b p r p r 0 M:=fun a ha=>
 ⟨a,ha,id,by simp,fun _ _ _=>by simp,fun _ _ _=>by simp,fun x hs ht=>
  ⟨hs,ht,fun t ht' g hg=>by have h0:t=0:=(by omega);subst h0;exact qbl hs hr hc g hg⟩⟩
private lemma Qs.trans {d:Qc lay} {b:ℤ→ G} {p₁ p₂ p₃:ℤ} {r₁ r₂ r₃:G→ Fin n} {T₁ T₂:ℕ} {M:ℤ} (h₁:Qs d b p₁ r₁ p₂ r₂ T₁ M) (h₂:Qs d b p₂ r₂ p₃ r₃ T₂ M):Qs d b p₁ r₁ p₃ r₃ (T₁+T₂) M:=fun a ha=>by
 have ⟨_,_,_,_,_,w,y⟩:=cB (code:=code)
 obtain ⟨md,u,e,j,l,q,I⟩:=h₂ a ha
 obtain ⟨bf,v,c,f,k,o,H⟩:=h₁ md u
 have z:(0:ℤ)≤ T₂*(code.K+1):=by positivity
 refine ⟨bf,v,fun h=>c (e h),by push_cast;linarith,fun J m hm=>?_,fun J m hm=>?_,fun x hs ht=>?_⟩
 · have hd:=sdE.1 J;have e2:=l J m (by push_cast at hm;nlinarith)
   have e1:=k J (m+(p₃-p₂)+T₂*(code.K+1)*d.qM) (by rw[hd];push_cast at hm;nlinarith)
   rw[show m+(p₃-p₁)+((T₁+T₂:ℕ):ℤ)*(code.K+1)*d.qM=(m+(p₃-p₂)+T₂*(code.K+1)*d.qM)+(p₂-p₁)+T₁*(code.K+1)*d.qM by push_cast;ring,e1,e2]
 · have hd:=sdE.2 J;have e2:=q J m (by push_cast at hm;nlinarith)
   have e1:=o J (m-(p₃-p₂)+T₂*(code.K+1)*d.qM) (by rw[hd];push_cast at hm;nlinarith)
   rw[show m-(p₃-p₁)+((T₁+T₂:ℕ):ℤ)*(code.K+1)*d.qM=(m-(p₃-p₂)+T₂*(code.K+1)*d.qM)-(p₂-p₁)+T₁*(code.K+1)*d.qM by push_cast;ring,e1,e2]
 · obtain ⟨A,B,C⟩:=H x hs ht;obtain ⟨D,E,F⟩:=I (d.step^[T₁] x) A B
   refine ⟨by rwa[show T₁+T₂=T₂+T₁ by omega,iterate_add_apply],by rwa[show T₁+T₂=T₂+T₁ by omega,iterate_add_apply],fun t ht' g hg=>?_⟩
   by_cases L:t≤ T₁;exact C t L g hg
   rw[show t=(t-T₁)+T₁ by omega,iterate_add_apply] at hg;exact F (t-T₁) (by omega) g hg
private lemma eMM {d:Qc lay} {c:ℤ→ G} {p₁ p₂:ℤ} {r₁ r₂:G→ Fin n} {T:ℕ} {M₁ M₂:ℤ} (h:Qs d c p₁ r₁ p₂ r₂ T M₁) (l:M₂≤ M₁):Qs d c p₁ r₁ p₂ r₂ T M₂:=fun a ha=>
 let ⟨b,hb,e,f,k,j,hr⟩:=h a ha;⟨b,hb,e,f,k,j,fun x hs ht=>let ⟨u,v,w⟩:=hr x hs ht;⟨u,v,fun t ht' g hg=>le_trans l (w t ht' g hg)⟩⟩
private lemma eRd {d:Qc lay} {c:ℤ→ G} {p₁ p₂:ℤ} {r₁ r₂:G→ Fin n} {M:ℤ} (q:Qk d c r₁ p₁ r₂ p₂ d.step (code.K+1)) (e:p₁-p₂≤ code.K) (h1:∀ g,r₁ g≠ z0 hn→ M≤ d.bus g) (h2:∀ g,r₂ g≠ z0 hn→ M≤ d.bus g) (k:M≤ d.bus (c p₁)-code.R) (l:M≤ d.bus (c p₂)-code.R):Qs d c p₁ r₁ p₂ r₂ 1 M:=fun a ha=>by
 obtain ⟨b,hb,f,j,h,hr⟩:=q.run a ha
 refine ⟨b,hb,f,by simpa using e,fun o m hm=>by simpa using j o m (by simpa using hm),fun o m hm=>by simpa using h o m (by simpa using hm),fun x hs ht=>?_⟩
 obtain ⟨hs',ht'⟩:=hr x hs ht
 exact ⟨hs',ht',fun t ht' g hg=>by
  cases t with
  | zero=>exact qbl hs h1 k g hg
  | succ t=>
   have h0:t=0:=(by omega);subst h0;exact qbl hs' h2 l g hg⟩
private lemma ssS {d:Qc lay} {pts₁ pts₂:ℤ→ G} {p sh:ℤ} {r z:G→ Fin n} (a:∀ i,p≤ i→ pts₁ i=pts₂ (i+sh)) (hs:Qj d r pts₁ p z):Qj d r pts₂ (p+sh) z:=by
 have he:∀ i,p+sh≤ i→ pts₂ i=pts₁ (i-sh):=fun i hi=>
  (by have:=a (i-sh) (by omega);rwa[show i-sh+sh=i by omega] at this:pts₁ (i-sh)=pts₂ i).symm
 have b:qaV code pts₁ p=qaV code pts₂ (p+sh):=funext fun g=>propext
  ⟨fun ⟨i,hi,hgi⟩=>⟨i+sh,by omega,a i hi ▸ hgi⟩,fun ⟨j,hj,hgj⟩=>⟨j-sh,by omega,by rwa[← he j hj]⟩⟩
 have e1:∀ i,p+sh≤ i→ pts₂ (i+1)=pts₁ (i-sh+1):=fun i hi=>by rw[he (i+1) (by omega),show i+1-sh=i-sh+1 by omega]
 refine ⟨⟨fun i hi=>by rw[he i hi,e1 i hi];exact hs.ch.step_lo (i-sh) (by omega),fun i hi=>by rw[he i hi,e1 i hi];exact hs.ch.step_hi (i-sh) (by omega),fun i hi=>by rw[he i hi,e1 i hi];exact hs.ch.h_step (i-sh) (by omega)⟩,
  ⟨fun i j hi hj c=>by rw[he i hi,he j hj];exact hs.onCh.1 (i-sh) (j-sh) (by omega) (by omega) (by omega),fun i hi=>by rw[he i hi];exact hs.onCh.2.1 (i-sh) (by omega),fun i hi=>by rw[he i hi];simpa[show i-sh=p↔ i=p+sh by omega] using hs.onCh.2.2.1 (i-sh) (by omega),fun i hi=>by rw[he i hi,e1 i hi];exact hs.onCh.2.2.2.1 (i-sh) (by omega),
   fun i hi=>by
    rw[he i hi];by_cases e:i=p+sh
    · subst e;simpa[show p+sh-sh=p by omega] using hs.onCh.2.2.2.2 p le_rfl
    · rw[he (i-1) (by omega),show i-1-sh=i-sh-1 by omega]
      simpa[show i-sh=p↔ i=p+sh by omega] using hs.onCh.2.2.2.2 (i-sh) (by omega)⟩,
  hs.fin,fun g hg=>hs.agr g (by rwa[b]),fun i hi=>by rw[he i hi];exact hs.miss (i-sh) (by omega),fun v hv i hi=>by rw[he i hi];exact hs.sep v hv (i-sh) (by omega)⟩
private lemma eSh {d:Qc lay} {pts₁ pts₂:ℤ→ G} {c sh:ℤ} (e:∀ i,c≤ i→ pts₁ i=pts₂ (i+sh)) {p₁ p₂:ℤ} (hp₁:c≤ p₁) (hp₂:c≤ p₂) {r₁ r₂:G→ Fin n} {T:ℕ} {M:ℤ} (h:Qs d pts₁ p₁ r₁ p₂ r₂ T M):Qs d pts₂ (p₁+sh) r₁ (p₂+sh) r₂ T M:=by
 have f:∀ z p,c≤ p→∀ m,qI code z pts₁ p m=qI code z pts₂ (p+sh) m:=fun z p hp m=>by
  by_cases hm:0≤ m;· rw[rtU hm,rtU hm,e (p+m) (by omega),show p+m+sh=p+sh+m by omega]
  · rw[rtL (by omega),rtL (by omega),e (p+(-1-m)) (by omega),show p+(-1-m)+sh=p+sh+(-1-m) by omega]
 intro a ha;obtain ⟨b,hb,g,j,l,k,hr⟩:=h a ha
 refine ⟨b,hb,g,by simpa using j,by simpa using l,by simpa using k,fun x hs ht=>?_⟩
 have o:=ssS (sh:=-sh) (fun i hi=>by have:=e (i-sh) (by omega);rw[show i-sh+sh=i by omega] at this;rw[← sub_eq_add_neg];exact this.symm) hs
 rw[show p₁+sh+ -sh=p₁ by omega] at o
 obtain ⟨hs',ht',hm'⟩:=hr x o (fun m hm=>by rw[f x p₁ hp₁ m];exact ht m hm)
 exact ⟨ssS (fun i hi=>e i (by omega)) hs',fun m hm=>by rw[← f _ p₂ hp₂ m];exact ht' m hm,hm'⟩
private lemma eQt (a2:Bool) {d:Qc lay} {a:ℤ→ G} {p:ℤ} {b:G→ Fin n} {H M:ℤ} (e:Qm d a p) (f:∀ g,b g≠ z0 hn→ d.bus g≤ H) (k:∀ g,d.step b g≠ z0 hn→ d.bus g≤ H) (l:H+code.L+code.K*code.D≤ d.bus (a p)) (o:∀ q,b q≠ z0 hn→ code.L+1000*code.R< ctx.qH q (a p)) (t:∀ g,b g≠ z0 hn→ M≤ d.bus g) (u:∀ g,d.step b g≠ z0 hn→ M≤ d.bus g) (hc:M≤ d.bus (a p)-code.R) :Qs d a p b (if a2 then p+code.K else p) (d.step b) 1 M:=by
 have ⟨_,_,a5,_,_,A,hL,hJ,_,hK⟩:=cc (code:=code);have y:=d2_eq (code:=code);let pj (j:ℕ):ℤ:=if a2 then p+j else p
 let hE:QY d a b p:=⟨.E fun _=>qas G (KM ctx code),fun _=>jY ctx _ _,d.Qx b,d.Qx,
  fun x hs _ a3=>by
   have h:=hs.Q9 (H:=H) (fun q hq=>by have:=f q hq;omega)
    (by linarith[Int.mul_nonneg (Nat.cast_nonneg code.K) (Nat.cast_nonneg code.D)]) o (fun c=>by rw[(a3 c).1];exact ⟨rfl,rfl⟩)
   exact ⟨h.1,fun m _=>h.2.1 m⟩⟩
 have hP:∀ j≤ code.K,Qk d a (d.QD^[j] (d.QA (d.Qx b))) (pj j) (d.step b) (pj code.K) (d.QD^[code.K-j]) (code.K-j):=fun j hj=>by
  induction a0:code.K-j generalizing j with
  | zero=>exact Qk.nil.cast (by rw[Qc.step,show j=code.K by omega]) (by rw[show j=code.K by omega]) rfl (by omega)
  | succ r ih=>
   set yj:=d.QD^[j] (d.QA (d.Qx b));obtain ⟨W,_⟩:=qaX k j (by omega);obtain ⟨V,_⟩:=qaX k (j+1) (by omega)
   have Y:((code.K-j:ℕ):ℤ)*code.D≤ code.K*code.D:=imr (by omega) (Nat.cast_nonneg _);have X:((code.K-(j+1):ℕ):ℤ)*code.D≤ code.K*code.D:=imr (by omega) (Nat.cast_nonneg _);have Z:p≤ pj j:=by dsimp[pj];split_ifs <;>omega
   have B:∀ v,code.qA yj v→ d.bus v≤ d.bus (a (pj j))+10*code.J:=fun v hv=>by have:=W v (fbs hv);have:=rbg e le_rfl Z;omega
   have C:∀ v w,code.qA yj v→ ctx.qH v w≤ code.D→∀ i,pj j≤ i→ 50*code.D< ctx.qH w (a i):=fun v w hv a4 i hi=>by have:=W v (fbs hv);have:=d.vO w v;have:=rbg e le_rfl (le_trans Z hi);exact qcz (d:=d) (by have:=ctx.qK w v;omega)
   have hsep':∀ v,code.qA (lay.P yj) v→∀ i,pj j≤ i→ 50*code.D< ctx.qH v (a i):=fun v hv i hi=>by have hv':code.jE (d.QD^[j+1] (d.QA (d.Qx b))) v:=(by rw[iterate_succ_apply'];exact (d.QU _ v).2 (fbs hv));have:=V v hv';have:=rbg e le_rfl (le_trans Z hi);exact qcz (d:=d) (by omega)
   let F:QY d a yj (pj j):=match a2 with
    | false=>⟨.P_idle,trivial,lay.P yj,lay.P,fun x hs hcl a3=>hs.qbH hcl B C hsep' a3.1 a3.2⟩
    | true=>⟨.P_con 0 (js code yj (a (pj j+1))) ((a (pj j+1))⁻¹*a (pj j)),⟨rfl,by rw[ctx.jT,ctx.qK];exact e.step_lo _ Z,by rw[ctx.jT,ctx.qK];exact e.step_hi _ Z⟩,
     lay.P yj,lay.P,fun x hs hcl a3=>by have h:=hs.qbT hcl B C (fun v hv i hi=>hsep' v hv i (by omega)) a3.1 a3.2.1 a3.2.2.1 a3.2.2.2.2.2.1 a3.2.2.2.1 a3.2.2.2.2.1 a3.2.2.2.2.2.2;exact ⟨h.1,by simp only[QN];split_ifs;exact h.2.2.1;exact h.2.2.2⟩⟩
   have Q:F.vT=lay.P yj:=by cases a2 <;>rfl
   have N:F.act.nextP (pj j)=pj (j+1):=by
    cases a2 with
    | false=>simp[F,pj,Qw.nextP]
    | true=>simp[F,pj,Qw.nextP];ring
   have I:Qk d a (d.QA F.vT) (pj (j+1)) (d.step b) (pj code.K) (d.QD^[r]) r:=by rw[Q];simpa[yj,Qc.QD,iterate_succ_apply',show code.K-(j+1)=r by omega] using ih (j+1) (by omega) (by omega)
   have S:F.op=lay.P:=by cases a2 <;>rfl
   exact Qk.qcg F rfl N I
    (by funext z;simp only[Function.comp_apply,S];change d.QD^[r] (d.QD z)=d.QD^[r+1] z;rw[← iterate_succ_apply d.QD]) (by omega)
 have a1:pj 0=p:=by cases a2 <;>simp[pj]
 have T:Qk d a (d.QA (d.Qx b)) p (d.step b) (pj code.K) (d.QD^[code.K]) code.K:=by simpa[a1,Function.iterate_zero] using hP 0 (Nat.zero_le _)
 have U:Qk d a b p (d.step b) (pj code.K) d.step (code.K+1):=
  Qk.qcg hE rfl (rfl:Qw.nextP p _=p) T (by funext z;simp[hE,Qc.step]) rfl
 exact eRd U (by cases a2 <;>simp) t u hc (le_trans hc (by linarith[rbg e le_rfl (show p≤ pj code.K by cases a2 <;>simp[pj])]))
private lemma eIt (l:Bool) {d:Qc lay} {a:ℤ→ G} {p₀:ℤ} {r₀:G→ Fin n} {H M:ℤ} (b:Qm d a p₀) (hb:∀ t g,(d.step^[t] r₀) g≠ z0 hn→ M≤ d.bus g∧ d.bus g≤ H) (c:H+code.L+code.K*code.D≤ d.bus (a p₀)) (u:M≤ d.bus (a p₀)-code.R) (T:ℕ) :Qs d a p₀ r₀ (if l then p₀+T*code.K else p₀) (d.step^[T] r₀) T M:=by
 have ⟨_,_,_,_,_,j,_,_,_,o⟩:=cc (code:=code);induction T with
 | zero=>simpa using qfc (fun g hg=>(hb 0 g hg).1) u
 | succ k ih=>
  set m:ℤ:=if l then p₀+k*code.K else p₀
  have hp:p₀≤ m:=by
   cases l with
   | false=>simp[m]
   | true=>simp[m];positivity
  have h:=le_trans c (rbg b le_rfl hp);have e:=eQt l (rcm b hp) (fun g hg=>(hb k g hg).2)
   (fun g hg=>(hb (k+1) g (by rwa[iterate_succ_apply'])).2) h
   (fun q hq=>by
    have h1:=(hb k q hq).2;have h2:=d.qa1 (a m) q;have h3:(10*code.D:ℤ)≤ code.K*code.D:=by rw[o];push_cast;linarith
    exact_mod_cast (show (code.L+1000*code.R:ℤ)< ctx.qH q (a m) by linarith[(Nat.cast_lt (α:=ℤ)).2 j]))
   (fun g hg=>(hb k g hg).1) (fun g hg=>(hb (k+1) g (by rwa[iterate_succ_apply'])).1) (le_trans u (by linarith[rbg b le_rfl hp]))
  rw[← iterate_succ_apply' d.step k r₀] at e;have f:=ih.trans e;cases l with
  | false=>simpa[m] using f
  | true=>simp only[m,↓reduceIte] at f ⊢;rwa[show p₀+(k:ℤ)*code.K+code.K=p₀+((k+1:ℕ):ℤ)*code.K by push_cast;ring] at f
private lemma qcy (d:Qc lay) (z:G→ Fin n) (q:G) (hq:d.QA z q≠ z0 hn) :∃ a,z a≠ z0 hn∧ ctx.qH q a≤ code.R+code.r:=by
 by_cases he:d.QA z q=z q
 · rw[he] at hq;exact ⟨q,hq,by rw[ctx.vf];omega⟩
 · have ⟨v,hv,hqv⟩: ∃ v,code.qA z v∧ q ∈ ctx.qD v code.R:=(by by_contra h;push Not at h;exact he (d.Vo z q h));obtain ⟨a,ha,hal⟩:=code.jO z z v (by simp) (fbs hv);rw[ctx.qO] at hqv ha
   exact ⟨a,hal,by have:=ctx.qJ q v a;have:=ctx.qK v a;have:=ctx.qK q v;omega⟩
private lemma qdw (d:Qc lay) (z:G→ Fin n) (q:G) (hq:d.QD z q≠ z0 hn) :∃ a,z a≠ z0 hn∧ ctx.qH q a≤ code.D+3*code.R:=by
 have hR:=(cc (code:=code)).2.1;obtain ⟨u,hu,hdu⟩:=qcy d (lay.P z) q hq;by_cases he:lay.P z u=z u
 · rw[he] at hu;exact ⟨u,hu,by omega⟩
 · obtain ⟨v,w₀,hsv,hvw⟩:=lay.QC he;have hdw:=vi code hsv.1
   obtain ⟨a,ha,hal⟩:=code.jO z z v (by simp) (fbs (vx code hsv.1));rw[ctx.qO] at ha
   have huv:ctx.qH u v≤ code.D+code.R:=by
    rcases hvw with h1 | h2
    · rw[ctx.qO] at h1;rw[ctx.qK] at h1;omega
    · rw[ctx.qO] at h2;rw[ctx.qK] at h2;have:=ctx.qJ u w₀ v;have:=ctx.qK w₀ v;omega
   exact ⟨a,hal,by have:=ctx.qJ q u v;have:=ctx.qJ q v a;rw[ctx.qK v a] at*;omega⟩
private lemma sbl (d:Qc lay) (y:G→ Fin n) (g:G) (hg:d.step y g≠ z0 hn) (B:ℤ) (hB:∀ q,y q≠ z0 hn→ B≤ d.bus q):B-(code.L+4*code.R+code.K*(code.D+3*code.R))≤ d.bus g:=by
 have hR:=(cc (code:=code)).2.1;have hE:∀ q,d.QA (d.Qx y) q≠ z0 hn→ B-(code.L+4*code.R)≤ d.bus q:=fun q hq=>by
  obtain ⟨a,ha,hda⟩:=qcy d (d.Qx y) q hq
  by_cases he:d.Qx y a=y a
  · rw[he] at ha;have:=d.vO a q;rw[ctx.qK] at this;linarith[hB a ha]
  · obtain ⟨b,hb,hdb⟩:=d.Vv he
    have:(ctx.qH b a:ℤ)≤ code.L+2*code.R:=by exact_mod_cast (ctx.qK b a ▸ hdb)
    have:(ctx.qH a q:ℤ)≤ code.R+code.r:=Nat.cast_le.2 (ctx.qK a q ▸ hda);linarith[hB b hb,d.vq b a,d.vq a q,(Nat.cast_lt.2 hR:(10*code.r:ℤ)< code.R)]
 have go:∀ k z C,(∀ a,z a≠ z0 hn→ C≤ d.bus a)→∀ q,d.QD^[k] z q≠ z0 hn→ C-k*(code.D+3*code.R)≤ d.bus q:=fun k=>by
  induction k with
  | zero=>intro z C hC q hq;simpa using hC q hq
  | succ k ih=>
   intro z C hC q hq;rw[iterate_succ_apply] at hq;have:=ih (d.QD z) (C-(code.D+3*code.R)) (fun a ha=>by obtain ⟨b,hb,hdb⟩:=qdw d z a ha;have:=d.vO b a;rw[ctx.qK] at this;linarith[hC b hb]) q hq
   push_cast at*;linarith
 linarith[go code.K (d.QA (d.Qx y)) (B-(code.L+4*code.R)) hE g hg]
private lemma eGP {d:Qc lay} {c:ℤ→ G} {p₁ p₂:ℤ} {r₁ r₂:G→ Fin n} {F:(G→ Fin n)→(G→ Fin n)} (T:ℕ) (pl:Qk d c r₁ p₁ r₂ p₂ F (T*(code.K+1))) (j:p₁-p₂≤(T:ℤ)*code.K) (M:ℤ) (e:∀ x,F x=d.step^[T] x) (f:∀ g,r₁ g≠ z0 hn→ M+T*(code.L+4*code.R+code.K*(code.D+3*code.R))≤ d.bus g) (h:M+T*(code.L+4*code.R+code.K*(code.D+3*code.R))≤ d.bus (c p₁)-code.R) :Qs d c p₁ r₁ p₂ r₂ T M:=fun a ha=>by
 obtain ⟨b,hb,l,q,o,hr⟩:=pl.run a ha
 refine ⟨b,hb,l,j,fun v m hm=>by simpa using q v m (by push_cast at hm ⊢;exact hm),fun v m hm=>by simpa using o v m (by push_cast at hm ⊢;exact hm),fun x hs ht=>?_⟩
 obtain ⟨hs',ht'⟩:=hr x hs ht
 refine ⟨by rwa[e] at hs',by rwa[e] at ht',fun t ht' g hg=>?_⟩
 set u:ℤ:=code.L+4*code.R+code.K*(code.D+3*code.R);have go:∀ k≤ T,∀ g,(d.step^[k] x) g≠ z0 hn→ M+(T-k:ℕ)*u≤ d.bus g:=fun k=>by
  induction k with
  | zero=>intro _ g hg;simpa using qbl hs f h g hg
  | succ k ih=>
   intro hk g hg;rw[iterate_succ_apply'] at hg;have:((T-(k+1):ℕ):ℤ)*u+u=((T-k:ℕ):ℤ)*u:=by rw[show T-k=T-(k+1)+1 by omega];push_cast;ring
   linarith[sbl d _ g hg _ (ih (by omega))]
 linarith[go t ht' g hg,Int.mul_nonneg (Nat.cast_nonneg (T-t)) (show 0≤ u by dsimp[u];positivity)]
private lemma pzr {d:Qc lay} {a:ℤ→ G} {I₀ b:ℤ} {T:ℕ} {tr:ℤ→ Vc ctx code} (e:∀ z:ℤ,-b≤ z→ z< b→ tr z=v6 ctx code) (f:(code.W:ℤ)+((T+1)*(code.K+1):ℤ)*(10*code.W+2)≤ b) {z₀:G→ Fin n} (hs₀:Qj d (qS hn) a I₀ z₀) (ht₀:∀ m,qI code z₀ a I₀ m=tr m) :Qj d (qS hn) a I₀ (d.step^[T] z₀)∧∀ m,qI code (d.step^[T] z₀) a I₀ m=tr (m+T*(code.K+1)*d.qM):=by
 have hW:code.W=10 ^ 6:=(cc (code:=code)).2.2.2.2.2.2.2.2.1;have g:(1:ℤ)≤ code.W:=by rw[hW];norm_num
 have l:∀ (k j:ℕ) (m:ℤ),k< T→ j≤ code.K+1→-1≤ m→ m< code.W→ tr (m+((k:ℤ)*(code.K+1)+j)*d.qM)=v6 ctx code:=fun k j m hk hj h1 h2=>by
  have:((k:ℤ)*(code.K+1)+j)*(10*code.W)<((T+1)*(code.K+1):ℤ)*(10*code.W+2):=by nlinarith[show (k:ℤ)*(code.K+1)+j≤(T+1)*(code.K+1) by nlinarith,show (1:ℤ)≤(T+1:ℤ)*(code.K+1) by nlinarith]
  have:(0:ℤ)≤((k:ℤ)*(code.K+1)+j)*(10*code.W):=by positivity
  apply e <;>rcases d.qdo with h | h <;>rw[h] <;>linarith
 have go:∀ k≤ T,Qj d (qS hn) a I₀ (d.step^[k] z₀)∧∀ m,qI code (d.step^[k] z₀) a I₀ m=tr (m+k*(code.K+1)*d.qM):=fun k=>by
  induction k with
  | zero=>intro _;simpa using ⟨hs₀,ht₀⟩
  | succ k ih=>
   intro hk;obtain ⟨o,q⟩:=ih (by omega);set F:=d.step^[k] z₀;have C:=o.Q9 (H:=d.bus (a I₀)-code.L) (fun _ h=>(h rfl).elim) (by omega) (fun _ h=>(h rfl).elim)
    fun c=>by rw[q 0,show (0:ℤ)+k*(code.K+1)*d.qM=0+((k:ℤ)*(code.K+1)+(0:ℕ))*d.qM by ring,l k 0 0 (by omega) (by omega) (by omega) (by omega)];exact ⟨rfl,rfl⟩
   have r:=(by simpa[d.V2] using C.1:Qj d (qS hn) a I₀ (d.Qx F)).qbG;have D:∀ j≤ code.K,Qj d (qS hn) a I₀ (d.QD^[j] (d.QA (d.Qx F)))∧∀ m,qI code (d.QD^[j] (d.QA (d.Qx F))) a I₀ m=tr (m+(k*(code.K+1)+j+1)*d.qM):=fun j=>by
    induction j with
    | zero=>intro _;exact ⟨by simpa[d.Q4] using r.1,fun m=>by simp only[Function.iterate_zero,id_eq];rw[r.2 m,C.2.1 _,q _];congr 1;ring⟩
    | succ j ihj=>
     intro hj;obtain ⟨t,u⟩:=ihj (by omega);set J:=d.QD^[j] (d.QA (d.Qx F));have w:∀ m:ℤ,-1≤ m→ m< code.W→ qI code J a I₀ m=v6 ctx code:=fun m h1 h2=>by
      rw[u m,show m+(k*(code.K+1)+j+1)*d.qM=m+((k:ℤ)*(code.K+1)+((j+1:ℕ):ℤ))*d.qM by push_cast;ring]
      exact l k (j+1) m (by omega) (by omega) h1 h2
     have ⟨E,A⟩:=t.qbH (fun m h1 h2=>by rw[w m (by omega) h2];rfl) (fun v hv=>(vd code v hv).elim) (fun v _ hv=>(vd code v hv).elim)
      (fun v hv=>(vd code v (by simpa[lay.Vq] using hv)).elim) (by rw[w 0 (by omega) (by rw[hW];norm_num)];rfl) (by rw[w 1 (by omega) (by rw[hW];norm_num)];rfl)
     have ⟨hS,B⟩:=(by simpa[lay.Vq] using E:Qj d (qS hn) a I₀ (lay.P J)).qbG;exact ⟨by simpa[iterate_succ_apply',Qc.QD,d.Q4] using hS,fun m=>by rw[iterate_succ_apply',Qc.QD,B m,A _,u _];congr 1;push_cast;ring⟩
   obtain ⟨x,y⟩:=D code.K le_rfl
   exact ⟨by simpa[iterate_succ_apply',Qc.step] using x,fun m=>by rw[iterate_succ_apply',Qc.step,y m];congr 1;push_cast;ring⟩
 exact go T le_rfl
private lemma qG (P a:ℤ) (D:ℕ) (hD:0< D):P≤ a+(((max P a-a).toNat/D+1:ℕ):ℤ)*D:=by
 have:=Nat.lt_div_mul_add hD (a:=(max P a-a).toNat);have h1:(max P a-a).toNat≤((max P a-a).toNat/D+1)*D:=by nlinarith
 have h2:((max P a-a).toNat:ℤ)≤(((max P a-a).toNat/D+1:ℕ):ℤ)*D:=by exact_mod_cast h1
 have:=le_max_left P a;omega
private lemma bso {d:Qc lay} {q:ℤ→ G} {r:G→ Fin n} {H:ℤ} {t:ℤ→ Vc ctx code} (c:Qm d q 0) (f:Qb hn r) (o:∀ i,RecOk (code:=code) (t i))
 (h:∀ g,r g≠ z0 hn→ d.bus g≤ H) (b:d.bus (q 0)=H+code.L) :
 ∃ x,Qj d r q 0 x∧∀ m,qI code x q 0 m=t m:=by
 have ⟨rZ,lZ,r0,_,rz,_,_⟩:=cB (code:=code);exact ⟨qaA r q 0 t,qbu c f o
  (fun i hi g hg=>by
   by_contra hne;rw[ctx.qO] at hg;have dg:(ctx.qH (q i) g:ℤ)≤ 22*code.R:=by exact_mod_cast hg
   linarith only[h g hne,d.vq (q i) g,rbg c le_rfl hi,dg,b,rZ,lZ,r0])
  (fun v hv i hi=>by
   obtain ⟨u,hu,ul⟩:=code.jO r r v (by simp) (fbs hv);rw[ctx.qO] at hu
   exact qcz (d:=d) (by push_cast;linarith only[h u ul,d.vq v u,rbg c le_rfl hi,Int.ofNat_le.2 hu,b,rZ,lZ,r0,rz]))⟩
private lemma qfd {d:Qc lay} {a b:ℤ→ G} {x₀ y₁ y₂ y₃:G→ Fin n} {c e f:ℤ→ Vc ctx code} {g k:ℕ} {l o q:ℤ} (r:(k:ℤ)+g*code.K≤ l) (t:(k:ℤ)=code.W+((g+1)*(code.K+1):ℤ)*(10*code.W+2)) (u:o=l+k) (v:∀ m,Ql d m→ qI code y₁ a (g*code.K) m=e m) (w:∀ m,Ql d m→ qI code x₀ b 0 m=c m) (A:∀ m,qI code y₃ b l m=f (m+g*(code.K+1)*d.qM)) (B:∀ z,0≤ z→ o≤ l+z→ f z=qI code x₀ b 0 (l+z)) (C:∀ z,z< 0→ o≤ l+(-1-z)→ f z=qI code x₀ b 0 (-1-(l+(-1-z)))) (D:0≤ d.qM→∀ m:ℤ,code.W+g*(code.K+1)≤ m→ c (m+((g*code.K:ℤ)-0)+(g*(code.K+1):ℕ)*d.qM)=e m) (E:d.qM< 0→∀ m:ℤ,m< -1-g*(code.K+1)→ c (m-((g*code.K:ℤ)-0)+(g*(code.K+1):ℕ)*d.qM)=e m) (F:∀ i:ℤ,(g*code.K:ℤ)≤ i→ (d.bus (b i)< q→ code.qB y₂ (b i)=code.qB y₁ (a i))∧ (q≤ d.bus (b i)→ code.qB y₂ (b i)=code.qB y₃ (b i))) (H:∀ j:ℤ,0≤ j→ j≤ l→ d.bus (b j)< q) (I:∀ j:ℤ,0≤ j→ q≤ d.bus (b j)→ o≤ j) :∀ J,Ql d J→ qI code y₂ b (g*code.K) J=e J:=fun J L=>by
 have ⟨_,_,_,_,_,w1,_⟩:=cB (code:=code);have w0:(0:ℤ)≤ code.W:=by omega
 set K:ℤ:=g*code.K;set T:ℤ:=g*(code.K+1);have Y:0≤ K:=by positivity
 have Z:0≤ T:=by positivity
 have U:(0:ℤ)≤ k:=by omega
 have X:T≤((g+1)*(code.K+1):ℤ)*(10*code.W+2):=by dsimp[T];nlinarith[show (0:ℤ)≤(g+1:ℤ)*(code.K+1) by positivity]
 have V:(g*(code.K+1):ℕ)*d.qM=T*d.qM:=by push_cast[T];rfl
 by_cases h0:0≤ J
 · rw[rtU h0];by_cases M:d.bus (b (K+J))< q
   · rw[(F _ (by omega)).1 M,← rtU (code:=code) (x:=y₁) (pts:=a) (p:=K) h0,v J L]
   · have N:=I _ (by omega) (not_lt.1 M)
     have P:0≤ d.qM:=by by_contra h;simp only[Ql,h,↓reduceIte] at L;exact M (H _ (by omega) (by omega))
     have Q:=sdE.1 P;have R:0≤ T*d.qM:=Int.mul_nonneg Z (by rw[Q];omega)
     rw[(F _ (by omega)).2 (not_lt.1 M),show K+J=l+(K+J-l) by omega,← rtU (code:=code) (x:=y₃) (pts:=b) (p:=l) (m:=K+J-l) (by omega),A,B _ (by omega) (by omega),show l+(K+J-l+T*d.qM)=J+(K-0)+T*d.qM by ring,w _ (by simp only[Ql,P,↓reduceIte];dsimp[T] at R ⊢;omega)]
     have h:=D P J (by omega);rwa[V] at h
 · rw[rtL (by omega)]
   by_cases M:d.bus (b (K+(-1-J)))< q
   · rw[(F _ (by omega)).1 M,← rtL (code:=code) (x:=y₁) (pts:=a) (p:=K) (by omega),v J L]
   · have N:=I _ (by omega) (not_lt.1 M)
     have P:d.qM< 0:=by by_contra h;push Not at h;simp only[Ql,h,↓reduceIte] at L;exact M (H _ (by omega) (by omega))
     have Q:=sdE.2 P;have R:0≤ T*(10*code.W):=by dsimp[T];positivity
     have S:J< -1-T:=(by omega);rw[(F _ (by omega)).2 (not_lt.1 M),show K+(-1-J)=l+(-1-(-1-(K+(-1-J)-l))) by omega,← rtL (code:=code) (x:=y₃) (pts:=b) (p:=l) (m:=-1-(K+(-1-J)-l)) (by omega),A,C _ (by rw[Q,mul_neg];omega) (by rw[Q,mul_neg];omega),show -1-(l+(-1-(-1-(K+(-1-J)-l)+T*d.qM)))=J-(K-0)+T*d.qM by ring,w _ (by simp only[Ql,not_le.2 P,↓reduceIte];rw[Q,mul_neg];dsimp[T] at R S ⊢;omega)]
     have h:=E P J S;rwa[V] at h
private lemma s3g {d:Qc lay} {c f:ℤ→ G} {rs rf:G→ Fin n} {o w y A B:ℕ} {H0 M:ℤ} (ci:Qm d c 0) (cp:Qm d f 0) (pi:∀ i:ℤ,i≤ y→ f i=c i) (bi:∀ i:ℕ,d.bus (c i)=H0+code.L+i*code.D) (J:∀ g,rs g≠ z0 hn→ d.bus g≤ H0) (fs:Qb hn rs) (ff:Qb hn rf) (fl:∀ g,rf g≠ z0 hn→ d.bus g≤ H0+((o*code.K:ℕ):ℤ)*code.D+2*code.R) (N:Qs d c 0 rs (o*code.K) rf o M) (Mh:∀ b:ℤ,H0+code.L≤ b→ M≤ b) (P:∀ t:ℕ,Qh ctx (d.step^[t]) (t*B)) (Q:y=(o+w)*code.K) (S:A=code.W+(o+1)*(code.K+1)*(10*code.W+2)) (T:A+4*o*B+100*code.R+10≤ w) :Qs d f 0 rs (o*code.K) rf o M:=fun k ha=>by
 have ⟨_,_,_,_,_,a4,_,_,_,hK⟩:=cc (code:=code);have ⟨rZ,lZ,r0,d0,rz,w1,K4⟩:=cB (code:=code);have w0:(0:ℤ)≤ code.W:=by omega
 have TR:(0:ℤ)≤ o*B:=by positivity
 have a5:(0:ℤ)≤ o*code.K:=by positivity
 have t1:(0:ℤ)≤ o*(code.K+1):=by positivity
 have a6:(0:ℤ)≤ A:=by omega
 have we:(A:ℤ)=code.W+((o+1)*(code.K+1):ℤ)*(10*code.W+2):=by rw[S];push_cast;rfl
 have a7:(1:ℤ)≤ A:=by rw[we];nlinarith
 have b0:=bi 0;simp only[Nat.cast_zero,zero_mul,add_zero] at b0;obtain ⟨l,Z,U,V,Y,X,a0⟩:=N k ha;refine ⟨l,Z,U,V,Y,X,fun x₂ hs₂ ht₂=>?_⟩
 have a1:∀ d9:ℤ,RecOk (code:=code) (qI code x₂ f 0 d9):=fun d9=>by
  by_cases h:0≤ d9;{rw[rtU h];have v:=code.jn x₂ _ (hs₂.onCh.2.1 (0+d9) (by omega));exact ⟨v.2.2.1,v.2.2.2.2.1⟩};{rw[rtL (by omega)];have v:=code.jn x₂ _ (hs₂.onCh.2.1 (0+(-1-d9)) (by omega));exact ⟨v.2.2.2.1,v.2.2.2.2.2⟩}
 let mb:ℤ→ Vc ctx code:=fun d9=>if Ql d d9 then l d9 else qI code x₂ f 0 d9
 have b5:∀ i,RecOk (code:=code) (mb i):=fun i=>by change RecOk (if Ql d i then l i else qI code x₂ f 0 i);split_ifs <;>first | exact Z i | exact a1 i
 obtain ⟨x₁,b7⟩:=bso ci fs b5 J b0
 obtain ⟨b9,c0,c1⟩:=a0 x₁ b7.1 (fun d9 hm=>by rw[b7.2 d9];simp[mb,hm])
 set TK:ℤ:=o*code.K;set C:ℤ:=(o+(w/2:ℕ):ℤ)*code.K;set E:ℤ:=C+A;set F:ℤ:=d.bus (f E)+code.R+o*B+2;set H:ℤ:=F+20*code.R;set I:ℤ:=d.bus (c y)-code.R;have c2:H=F+20*code.R:=rfl;have tI:TK≤ C:=imr (by omega:(o:ℤ)≤ o+(w/2:ℕ)) (Nat.cast_nonneg _);have tj:TK≤ y:=by change ((o*code.K:ℕ):ℤ)≤ y;rw[Q];exact_mod_cast Nat.mul_le_mul_right code.K (Nat.le_add_right _ _)
 have K2:2≤ code.K:=by rw[hK];omega
 have c6:(0:ℤ)≤ E:=by omega
 have c7:C=(((o+w/2)*code.K:ℕ):ℤ):=by simp[C]
 have c4:E< y:=by
  have h1:A<(w-w/2)*code.K:=lt_of_lt_of_le (by omega) (le_trans (by omega:w≤(w-w/2)*2) (Nat.mul_le_mul_left _ K2));have h2:(o+w/2)*code.K+A<(o+w)*code.K:=by have:=Nat.add_lt_add_left h1 ((o+w/2)*code.K);rwa[← Nat.add_mul,show o+w/2+(w-w/2)=o+w by omega] at this
  rw[show E=C+A from rfl,c7,Q];exact_mod_cast h2
 have c5:(A:ℤ)+TK≤ C:=by
  have hq2:A≤(w/2)*code.K:=le_trans (by omega:A≤ 2*(w/2)) (by rw[mul_comm];exact Nat.mul_le_mul_left _ K2)
  have h2:A+o*code.K≤(o+w/2)*code.K:=by rw[Nat.add_mul];omega
  rw[c7,show TK=((o*code.K:ℕ):ℤ) from (Nat.cast_mul o code.K).symm];exact_mod_cast h2
 have a3:F+50*code.R< I-o*B:=by
  have h1:=cp.qbp c6 (le_of_lt c4);rw[pi y le_rfl] at h1;have c8:(A:ℤ)+4*o*B+100*code.R+10≤ w:=by exact_mod_cast T
  have d2:(w:ℤ)≤ 2*((w-w/2:ℕ):ℤ):=by exact_mod_cast (show w≤ 2*(w-w/2) by omega)
  have d1:2*(w:ℤ)≤((w-w/2:ℕ):ℤ)*code.K:=
   le_trans (by omega:2*(w:ℤ)≤((w-w/2:ℕ):ℤ)*4) (Int.mul_le_mul_of_nonneg_left K4 (Nat.cast_nonneg _))
  have c9:(y:ℤ)-E=((w-w/2:ℕ):ℤ)*code.K-A:=by dsimp[E,C];rw[Q,show o+w=(o+w/2)+(w-w/2) by omega];push_cast;ring
  have d3:(4*o*B+100*code.R+10:ℤ)≤ y-E:=by omega
  have D2p:(1:ℤ)≤((code.D/2:ℕ):ℤ):=by omega
  have d4:(4*o*B+100*code.R+10:ℤ)≤(y-E)*((code.D/2:ℕ):ℤ):=
   le_trans d3 (by simpa only[mul_one] using Int.mul_le_mul_of_nonneg_left D2p (by linarith only[d3,TR,r0]))
  dsimp[F,I];linarith only[h1,d4,TR,r0]
 let tr:ℤ→ Vc ctx code:=fun d9=>
  if 0≤ d9 then (if E≤ C+d9 then qI code x₂ f 0 (C+d9) else v6 ctx code)
  else (if E≤ C+(-1-d9) then qI code x₂ f 0 (-1-(C+(-1-d9))) else v6 ctx code)
 have b6:∀ i,RecOk (code:=code) (tr i):=fun i=>by change RecOk (if 0≤ i then (if E≤ C+i then qI code x₂ f 0 (C+i) else v6 ctx code) else (if E≤ C+(-1-i) then qI code x₂ f 0 (-1-(C+(-1-i))) else v6 ctx code));split_ifs <;>first | exact a1 _ | exact vI
 obtain ⟨zt,b8⟩: ∃ zt,Qj d (qS hn) f C zt∧∀ m,qI code zt f C m=tr m:=
  ⟨qaA (qS hn) f C tr,qbu (rcm cp (by omega:(0:ℤ)≤ C)) (by simp[Qb,jw,qS])
   b6 (fun _ _ _ _=>rfl) (fun v hv _ _=>(vd code v hv).elim)⟩
 have c3:H0+code.L≤ d.bus (f E):=by have h:=rbg cp le_rfl c6;rw[pi 0 (by omega)] at h;omega
 have b1:∀ g,d.bus g< I→ x₂ g=x₁ g:=fun g hg=>by
  by_cases hc:qaV code f 0 g
  · obtain ⟨i,hi,d3⟩:=hc;have e3:=cil cp (Nat.cast_nonneg y) d3 (by rwa[pi y le_rfl])
    have ei:=pi i (le_of_lt e3);have e2:∀ d9,qI code x₂ f 0 d9=qI code x₁ c 0 d9:=fun d9=>by rw[b7.2 d9];dsimp[mb];split_ifs with h;exact ht₂ d9 h;rfl
    exact code.vS x₂ x₁ (f i) (hs₂.onCh.2.1 i hi) (ei ▸ b7.1.onCh.2.1 i hi) (beq
     (by rw[hs₂.onCh.2.2.1 i hi,ei,b7.1.onCh.2.2.1 i hi])
     (by rw[hs₂.onCh.2.2.2.1 i hi,ei,b7.1.onCh.2.2.2.1 i hi,pi (i+1) (by omega)])
     (by rw[hs₂.onCh.2.2.2.2 i hi,ei,b7.1.onCh.2.2.2.2 i hi];split_ifs;rfl;rw[pi (i-1) (by omega)]) (by simpa[rtU hi,ei] using e2 i) (by simpa[rtL (by omega : -1-i< 0),show -1-(-1-i)=i by omega,ei] using e2 (-1-i))) g d3
  · rw[hs₂.agr g hc,b7.1.agr g fun ⟨i,hi,d3⟩=>hc ⟨i,hi,by rwa[pi i (le_of_lt (cil ci (Nat.cast_nonneg y) d3 hg))]⟩]
 have b2:∀ g,F-o*B≤ d.bus g→ x₂ g=zt g:=fun g hg=>by
  by_cases hc:qaV code f 0 g
  · obtain ⟨i,hi,d3⟩:=hc
    have hic:E≤ i:=by
     by_contra h;rw[ctx.qO] at d3;dsimp[F] at hg;have e0:(ctx.qH (f i) g:ℤ)≤ code.R:=by exact_mod_cast d3
     linarith only[hg,d.qa1 g (f i),rbg cp hi (by omega:i≤ E),e0,TR,r0]
    have e1:C≤ i:=(by omega);have h0:i≠ 0:=by omega
    have hI:i≠ C:=(by omega);exact code.vS x₂ zt (f i) (hs₂.onCh.2.1 i hi) (b8.1.onCh.2.1 i e1) (beq
     (by rw[hs₂.onCh.2.2.1 i hi,b8.1.onCh.2.2.1 i e1];simp[h0,hI]) (by rw[hs₂.onCh.2.2.2.1 i hi,b8.1.onCh.2.2.2.1 i e1]) (by rw[hs₂.onCh.2.2.2.2 i hi,b8.1.onCh.2.2.2.2 i e1];simp[h0,hI]) (by have e:=b8.2 (i-C);rw[rtU (by omega),show C+(i-C)=i by omega] at e;dsimp[tr] at e;rw[if_pos (by omega),if_pos (by omega),show C+(i-C)=i by omega,rtU hi,zero_add] at e;exact e.symm)
     (by have e:=b8.2 (-1-(i-C));rw[rtL (by omega),show C+(-1-(-1-(i-C)))=i by omega] at e;dsimp[tr] at e;rw[if_neg (by omega),if_pos (by omega),show -1-(C+(-1-(-1-(i-C))))= -1-i by omega,rtL (by omega),zero_add,show -1-(-1-i)=i by omega] at e;exact e.symm)) g d3
  · rw[hs₂.agr g hc,b8.1.agr g (fun ⟨i,hi,d3⟩=>hc ⟨i,by omega,d3⟩)]
    by_contra d8;dsimp[F] at hg;linarith only[J g d8,c3,r0,TR,hg]
 have b3:∀ t≤ o,∀ g,d.bus g< I-t*B→(d.step^[t] x₂) g=(d.step^[t] x₁) g:=fun t _ g hg=>
  P t x₂ x₁ g fun u hu=>b1 u (by
   rw[ctx.qO] at hu;have hdu:(ctx.qH u g:ℤ)≤ t*B:=by exact_mod_cast (ctx.qK g u ▸ hu)
   linarith only[hg,d.vO u g,hdu])
 have b4:∀ t≤ o,∀ g,F≤ d.bus g→(d.step^[t] x₂) g=(d.step^[t] zt) g:=fun t ht g hg=>
  P t x₂ zt g fun u hu=>b2 u (by
   rw[ctx.qO] at hu;have hdu:(ctx.qH g u:ℤ)≤ t*B:=by exact_mod_cast hu
   linarith only[hg,d.vO g u,hdu,imr (Nat.cast_le.2 ht) (Nat.cast_nonneg B)])
 obtain ⟨a8,a9⟩: Qj d (qS hn) f C (d.step^[o] zt)∧∀ m,qI code (d.step^[o] zt) f C m=tr (m+o*(code.K+1)*d.qM):=
  pzr (fun z hz1 hz2=>by dsimp[tr];by_cases h0:0≤ z <;>simp[h0,show ¬ E≤ C+z by dsimp[E];omega,show ¬ E≤ C+(-1-z) by dsimp[E];omega]) (le_of_eq we.symm) b8.1 b8.2
 have lfI:∀ i:ℤ,TK≤ i→∀ g,rf g≠ z0 hn→ d.bus g+51*code.D< d.bus (f i):=fun i hi g hg=>by have d6:=rbg cp (Nat.cast_nonneg (o*code.K)) (by push_cast;exact hi:((o*code.K:ℕ):ℤ)≤ i);rw[pi _ (by push_cast;exact tj)] at d6;have d7:=bi (o*code.K);have d5:=fl g hg;push_cast at d5 d6 d7;linarith only[d5,d6,d7,rZ,lZ]
 have lf:∀ g,rf g≠ z0 hn→ d.bus g< F-20*code.R:=fun g hg=>by have:=lfI E (by linarith only[tI,a6]) g hg;dsimp[F];linarith only[this,rZ,r0,TR]
 have a2:∀ i:ℤ,TK≤ i→
  (d.bus (f i)< H→ i+1≤ y∧ code.qA (d.step^[o] x₂) (f i)∧ code.qB (d.step^[o] x₂) (f i)=code.qB (d.step^[o] x₁) (c i))∧(H≤ d.bus (f i)→ C+1≤ i∧ code.qA (d.step^[o] x₂) (f i)∧ code.qB (d.step^[o] x₂) (f i)=code.qB (d.step^[o] zt) (f i)):=fun i hi=>
  ⟨fun hb=>by
   have hj:i< y:=by by_contra h;have h1:=rbg cp (Nat.cast_nonneg y) (by omega:(y:ℤ)≤ i);rw[pi y le_rfl] at h1;dsimp[I] at a3;linarith only[h1,hb,c2,a3,r0,TR]
   have ha:∀ a ∈ ctx.qD (f i) (20*code.R),(d.step^[o] x₂) a=(d.step^[o] x₁) a:=fun a ha=>by
    rw[ctx.qO] at ha;have hda:(ctx.qH a (f i):ℤ)≤ 20*code.R:=by exact_mod_cast (ctx.qK (f i) a ▸ ha)
    exact b3 o le_rfl a (by linarith only[hb,c2,a3,d.vO a (f i),hda,r0])
   exact ⟨by omega,(code.jJ _ _ _ ha).2 (by rw[pi i (le_of_lt hj)];exact b9.onCh.2.1 i hi),by simpa[pi i (le_of_lt hj)] using code.jL _ _ (f i) fun a ha'=>ha a (ctx.jl _ (by omega) ha')⟩,
   fun hb=>by
    have hI:E≤ i:=by by_contra h;dsimp[F] at c2;linarith only[hb,c2,rbg cp (by linarith only[a5,hi]) (by omega:i≤ E),r0,TR]
    have ha:∀ a ∈ ctx.qD (f i) (20*code.R),(d.step^[o] x₂) a=(d.step^[o] zt) a:=fun a ha=>by
     rw[ctx.qO] at ha;have hda:(ctx.qH (f i) a:ℤ)≤ 20*code.R:=by exact_mod_cast ha
     exact b4 o le_rfl a (by linarith only[hb,c2,d.vO (f i) a,hda])
    exact ⟨by omega,(code.jJ _ _ _ ha).2 (a8.onCh.2.1 i (by omega)),code.jL _ _ (f i) fun a ha'=>ha a (ctx.jl _ (by omega) ha')⟩⟩
 have lB:∀ j:ℤ,0≤ j→ j≤ C→ d.bus (f j)< H:=fun j hj1 hj2=>by dsimp[F] at c2;linarith only[c2,rbg cp hj1 (by omega:j≤ E),r0,TR]
 have gc:∀ j:ℤ,0≤ j→ H≤ d.bus (f j)→ E≤ j:=fun j hj1 hbj=>by by_contra h;dsimp[F] at c2;linarith only[hbj,c2,rbg cp hj1 (by omega:j≤ E),r0,TR]
 have g1:∀ b,b< H→ b< I-o*B:=fun b hb=>by omega
 have g2:∀ b,b< H→ b< d.bus (c y)-(22*code.R:ℕ):=fun b hb=>by dsimp[I] at a3;push_cast;omega
 refine ⟨⟨rcm cp a5,
  ⟨fun i j hi hj d8=>hs₂.onCh.1 i j (by omega) (by omega) d8,fun i hi=>if hb:d.bus (f i)< H then ((a2 i hi).1 hb).2.1 else ((a2 i hi).2 (not_lt.1 hb)).2.1,
   fun i hi=>if hb:d.bus (f i)< H then by rw[((a2 i hi).1 hb).2.2,b9.onCh.2.2.1 i hi]
    else by have ⟨hI,_,ed⟩:=(a2 i hi).2 (not_lt.1 hb);rw[ed,a8.onCh.2.2.1 i (by omega)];simp[show i≠ C by omega,show i≠ TK by omega],
   fun i hi=>if hb:d.bus (f i)< H then by have ⟨hj,_,ed⟩:=(a2 i hi).1 hb;rw[ed,b9.onCh.2.2.2.1 i hi,pi i (by omega),pi (i+1) hj]
    else by have ⟨hI,_,ed⟩:=(a2 i hi).2 (not_lt.1 hb);rw[ed,a8.onCh.2.2.2.1 i (by omega)],
   fun i hi=>if hb:d.bus (f i)< H then by have ⟨hj,_,ed⟩:=(a2 i hi).1 hb;rw[ed,b9.onCh.2.2.2.2 i hi,pi i (by omega)];by_cases h0:i=TK <;>simp[h0,pi (i-1) (by omega)]
    else by have ⟨hI,_,ed⟩:=(a2 i hi).2 (not_lt.1 hb);rw[ed,a8.onCh.2.2.2.2 i (by omega)];simp[show i≠ C by omega,show i≠ TK by omega]⟩,
  ff,fun g d6=>by
   by_cases hlt:d.bus g< H
   · rw[b3 o le_rfl g (g1 _ hlt)];exact b9.agr g fun ⟨i,hi,d3⟩=>d6 ⟨i,hi,by rwa[pi i (le_of_lt (cil ci (Nat.cast_nonneg y) d3 (by linarith only[g1 _ hlt,TR])))]⟩
   · rw[b4 o le_rfl g (by omega),a8.agr g fun ⟨i,hi,d3⟩=>d6 ⟨i,le_trans tI hi,d3⟩]
     symm;by_contra d8;linarith only[lf g d8,hlt,c2,r0],
  fun i hi g d3=>by
   by_cases hlt:d.bus g< H;{exact b9.miss i hi g (by rwa[← pi i (le_of_lt (cil cp (Nat.cast_nonneg y) d3 (by rw[pi y le_rfl];exact g2 _ hlt)))])};{by_contra d8;linarith only[lf g d8,hlt,c2,r0]},
  fun v hv i hi=>by obtain ⟨q,hq,hql⟩:=code.jO rf rf v (by simp) (fbs hv);rw[ctx.qO] at hq;exact qcz (d:=d) (by push_cast;linarith only[lfI i hi q hql,d.vq v q,Int.ofNat_le.2 hq,rZ,r0,rz])⟩,
  qfd (x₀:=x₂) c5 we rfl c0 ht₂ a9 (fun z h0 hc=>by dsimp only[tr];rw[if_pos h0,if_pos hc]) (fun z h0 hc=>by dsimp only[tr];rw[if_neg (by omega),if_pos hc]) Y X (fun i hi=>⟨fun hb=>((a2 i hi).1 hb).2.2,fun hb=>((a2 i hi).2 hb).2.2⟩) lB gc,
  fun t ht g hg=>by
   by_cases hlt:d.bus g< F;{exact c1 t ht g (by rwa[← b3 t ht g (by nlinarith only[hlt,a3,r0,TR,imr (Nat.cast_le.2 ht) (Nat.cast_nonneg B)])])};{dsimp[F] at hlt;linarith only[Mh (d.bus g) (by omega)]}⟩
private lemma mA (a b P:ℕ) (hP:0< P):((a+P-b%P)%P+b)%P=a%P:=by have hlt:=Nat.mod_lt b hP;rw[Nat.mod_add_mod,show a+P-b%P+b=a+P+b/P*P by have h:=Nat.div_add_mod b P;rw[Nat.mul_comm] at h;omega,Nat.add_mul_mod_self_right,Nat.add_mod_right]
private lemma dA (a P:ℕ) (hP:0< P):P ∣ a+(P-a%P)%P:=by have hlt:=Nat.mod_lt a hP;exact Nat.dvd_of_mod_eq_zero (by rw[Nat.add_mod,Nat.mod_mod,← Nat.add_mod,show a+(P-a%P)=(a/P+1)*P by have h:=Nat.div_add_mod a P;rw[Nat.mul_comm] at h;rw[Nat.add_mul,one_mul];omega];exact Nat.mul_mod_left _ _)
set_option maxHeartbeats 1600000 in
private lemma qez (d:Qc lay) (c:∃ db:ℕ→ℕ,∀ rem:G→ Fin n,Qb hn rem→ ∃ P:ℕ,0< P∧ d.step^[P] rem=rem∧ ∀ t g,(d.step^[t] rem) g≠ z0 hn→∃ q,rem q≠ z0 hn∧ ctx.qH g q≤ db (qL hn rem)) {m:ℕ} (rem₀:G→ Fin n) (e:Qb hn rem₀) (f:qL hn rem₀=m+1) :∃ (l o:ℤ) (r:G→ Fin n),Qb hn r∧ qL hn r=m∧ o≤ 0∧ ∀ (u v:ℤ),l≤ u→ ∃ (T₁:ℕ) (y:ℤ),0≤ y∧ Qs d (vz d u) 0 rem₀ y r T₁ o∧ v≤ d.bus (vz d u y):=by
 classical
 have ⟨_,_,_,c7,c8,_,_,_,_,hK⟩:=cc (code:=code);have c6:=d2_eq (code:=code);have ⟨rZ,lZ,r0,d0,rz,_,_⟩:=cB (code:=code);obtain ⟨db,E⟩:=c;obtain ⟨P₀,hP₀,a2,a3⟩:=E rem₀ e;have a4:(jw hn rem₀).Nonempty:=Set.nonempty_of_ncard_ne_zero (by change qL hn rem₀≠ 0;omega)
 let So:Finset G:=e.toFinset.biUnion fun q=>ctx.qD q (db (m+1))
 have scv:∀ t g,(d.step^[t] rem₀) g≠ z0 hn→ g ∈ So:=fun t g hg=>by obtain ⟨q,hq,hdq⟩:=a3 t g hg;rw[f] at hdq;exact Finset.mem_biUnion.2 ⟨q,e.mem_toFinset.2 hq,by rw[ctx.qO,ctx.qK];exact hdq⟩
 let Sl:Finset G:=So.filter fun g=>∃ t< P₀,(d.step^[t] rem₀) g≠ z0 hn
 have a5:Sl.Nonempty:=let ⟨q,hq⟩:=a4;⟨q,Finset.mem_filter.2 ⟨scv 0 q hq,0,hP₀,hq⟩⟩;obtain ⟨k,a6,a7⟩:=Finset.exists_max_image Sl d.bus a5;obtain ⟨kn,_,a8⟩:=Finset.exists_min_image Sl d.bus a5;obtain ⟨ts,_,a9⟩:=(Finset.mem_filter.1 a6).2;set H0:ℤ:=d.bus k;set k2:ℤ:=d.bus kn;set rs:=d.step^[ts] rem₀;have bo:∀ t g,(d.step^[t] rem₀) g≠ z0 hn→ k2≤ d.bus g∧ d.bus g≤ H0:=fun t g hg=>by
  have hm:=mp d.step rem₀ a2 t;rw[← hm] at hg;have hin:g ∈ Sl:=Finset.mem_filter.2 ⟨by rw[hm] at hg;exact scv t g hg,t%P₀,Nat.mod_lt _ hP₀,hg⟩
  exact ⟨a8 g hin,a7 g hin⟩
 have k1:k2≤ H0:=a8 k a6;let g6:ℤ→ G:=fun i=>d.ray k (code.L+i.toNat*code.D)
 have c5:∀ i:ℤ,0≤ i→ ctx.qH (g6 i) (g6 (i+1))=code.D∧ d.bus (g6 (i+1))-d.bus (g6 i)=code.D:=fun i hi=>by
  dsimp[g6];rw[show (i+1).toNat=i.toNat+1 by omega,Nat.add_mul,one_mul,← Nat.add_assoc]
  have:=d.qer k (code.L+i.toNat*code.D) (code.L+i.toNat*code.D+code.D);have:=d.qcC k (code.L+i.toNat*code.D);have:=d.qcC k (code.L+i.toNat*code.D+code.D);have:=d.vO (d.ray k (code.L+i.toNat*code.D+code.D)) (d.ray k (code.L+i.toNat*code.D));exact ⟨by omega,by omega⟩
 have ci:Qm d g6 0:=⟨fun i hi=>by linarith[(c5 i hi).1],fun i hi=>by linarith[(c5 i hi).1],fun i hi=>by linarith[(c5 i hi).2]⟩
 have bi:∀ i:ℕ,d.bus (g6 i)=H0+code.L+i*code.D:=fun i=>by simp only[g6,Int.toNat_natCast];rw[d.qcC];push_cast [H0];ring
 have b0:=bi 0;simp only[Nat.cast_zero,zero_mul,add_zero] at b0;have c4:∀ t,Qb hn (d.step^[t] rem₀)∧ qL hn (d.step^[t] rem₀)=m+1:=fun t=>by induction t with | zero=>exact ⟨e,f⟩| succ t ih=>rw[iterate_succ_apply'];exact ⟨(d.qd7 _ ih.1).1,by rw[(d.qd7 _ ih.1).2,ih.2]⟩
 have b1:ctx.qH (g6 0) k=code.L:=by have:=d.qer k 0 code.L;rw[d.qeT] at this;have:=d.qcC k code.L;have:=d.vO (d.ray k code.L) k;simp only[g6,Int.toNat_zero,zero_mul,add_zero];rw[ctx.qK];omega
 have i0:QX d g6 0 H0 (m+1) 0 rs:=⟨(c4 ts).1,(c4 ts).2,fun g hg=>by simpa using (bo ts g hg).2,fun h=>by omega⟩
 obtain ⟨r1,F0,b4,b2,b3⟩:=qcc ci (fun i _=>by rw[zero_add];exact le_of_eq (bi i).symm) i0 (some k) (fun tgt h=>by cases h;exact ⟨rfl,a9,by simpa using b1⟩)
 obtain ⟨dt,rf,Fp,b5,b6,b7,b8⟩:=qdD (H0:=H0) ci (fun i=>by rw[zero_add];exact le_of_eq (bi i).symm) 1 r1 le_rfl (by simpa using b2)
 obtain ⟨A,B,b9,c0⟩:=E rf b7.fin
 obtain ⟨km,j0,c1⟩:=d.qeK k
 let I:ℕ:=code.C*lay.qdO+lay.qdC+code.K*(lay.qeL+lay.qdC);let Tc:ℕ:=1+dt;let sl:ℤ:=code.L+4*code.R+code.K*(code.D+3*code.R);let Hf:ℤ:=H0+(Tc*code.K*code.D:ℕ)+2*code.R+db m;have c2:∀ s g,(d.step^[s] rf) g≠ z0 hn→ d.bus g≤ Hf:=fun s g hg=>by
  obtain ⟨q,hq,hdq⟩:=c0 s g hg;rw[b7.lc] at hdq;have hlv:=b7.qcH q hq;rw[if_neg (by omega)] at hlv
  have hlv':d.bus q≤ H0+(Tc*code.K*code.D:ℕ)+2*code.R:=by dsimp[Tc];push_cast at hlv ⊢;linarith only[hlv]
  dsimp[Hf];push_cast at hlv' ⊢;linarith only[hlv',d.vq g q,Int.ofNat_le.2 hdq]
 let wp:ℕ:=code.W+(Tc+1)*(code.K+1)*(10*code.W+2);let qs:ℕ:=km+wp+4*Tc*I+db (m+1)+db m+20*code.L+20*code.K*code.D+100*code.R+10;let ij:ℕ:=(Tc+qs)*code.K;have c3:km≤ code.L+ij*code.D:=by
  have:qs≤ ij:=by dsimp[ij];nlinarith[show 1≤ code.K by rw[hK];omega]
  have:qs≤ ij*code.D:=le_trans this (Nat.le_mul_of_pos_right _ c8);dsimp[qs] at this;omega
 let jj:ℤ:=j0+((code.L+ij*code.D-km:ℕ):ℤ);have je:g6 ij=ctx.z (d.sign*jj):=c1 _ c3;have a1:Qk d g6 rs 0 rf (Tc*code.K) (Fp ∘ F0) (Tc*(code.K+1)):=by simpa[Tc,Nat.add_mul,one_mul,Nat.add_assoc] using b4.trans b6
 have Z:∀ x,(Fp ∘ F0) x=d.step^[Tc] x:=fun x=>by rw[Function.comp_apply,b3.1,b5,← iterate_succ_apply d.step dt x,show dt.succ=Tc by dsimp[Tc];omega]
 let Mc:ℤ:=min 0 (k2-Tc*sl-db m-(code.L+2*code.R));have Q:Mc≤ k2-Tc*sl-db m-(code.L+2*code.R):=min_le_right _ _;have S:(0:ℤ)≤ Tc*sl:=Int.mul_nonneg (by omega) (by dsimp[sl];positivity)
 have M:Mc≤ k2:=by linarith only[Q,S,((by omega):(0:ℤ)≤ db m),rZ,lZ,r0]
 have Mh:∀ b:ℤ,H0+code.L≤ b→ Mc≤ b-code.R:=fun b hb=>by linarith only[hb,M,k1,rZ,lZ,r0]
 let M0:ℤ:=k2-Tc*sl-(code.L+2*code.R);have U:=eGP Tc a1 (by nlinarith) M0 Z
  (fun a ha=>by linarith only[(bo ts a ha).1,S,rZ,lZ,r0]) (by linarith only[b0,k1,S,rZ,lZ,r0])
 have V:=eMM U (M₂:=Mc) (by dsimp[M0];linarith only[Q,(Nat.cast_nonneg (db m):(0:ℤ)≤ db m)])
 have k3:∀ g,rf g≠ z0 hn→ M0≤ d.bus g:=fun g hg=>by
  obtain ⟨b',hb',_,_,_,_,hr'⟩:=U (fun _=>v6 ctx code) (fun _=>vI)
  obtain ⟨x',hx'⟩:=bso ci (c4 ts).1 hb' (fun a ha=>(bo ts a ha).2) b0
  obtain ⟨hsf',_,hmf'⟩:=hr' x' hx'.1 (fun i _=>hx'.2 i)
  have hnc:¬ qaV code g6 (Tc*code.K) g:=fun ⟨i,hi,hgi⟩=>by
   have hlv:=b7.qcH g hg;rw[if_neg (by omega)] at hlv;rw[ctx.qO] at hgi;have hge:=rbg ci (by omega) (by push_cast;exact hi:((Tc*code.K:ℕ):ℤ)≤ i)
   have hbp:=bi (Tc*code.K);dsimp[Tc] at hbp hge;push_cast at hlv hbp hge;linarith only[hlv,hge,hbp,d.vq (g6 i) g,Int.ofNat_le.2 hgi,rZ,lZ,r0]
  linarith only[hmf' Tc le_rfl g (by rwa[hsf'.agr g hnc])]
 have X:∀ s g,(d.step^[s] rf) g≠ z0 hn→ Mc≤ d.bus g:=fun s g hg=>by obtain ⟨q,hq,hdq⟩:=c0 s g hg;rw[b7.lc] at hdq;linarith only[k3 q hq,d.vq q g,Int.ofNat_le.2 (ctx.qK q g ▸ hdq),Q]
 refine ⟨max code.R (jj+2*(code.K*code.D:ℕ)),Mc,rf,b7.fin,b7.lc,min_le_left _ _,fun a0 Pm w=>?_⟩
 have k0:=le_trans (le_max_right _ _) w;let g8:ℕ:=(a0-jj).toNat;let qj:ℕ:=g8/(code.K*code.D)+1;have J:0< code.K*code.D:=Nat.mul_pos (by omega) c8;have slo:qj*code.K*(code.D/2)≤ g8:=by
  have hq1:=Nat.div_mul_le_self g8 (code.K*code.D);have h2:code.K*code.D=2*(code.K*(code.D/2)):=by rw[← Nat.mul_left_comm,c6]
  have ge1:1≤ g8/(code.K*code.D):=(Nat.le_div_iff_mul_le J).2 (by omega);have:g8/(code.K*code.D)*(code.K*code.D)=2*(g8/(code.K*code.D)*(code.K*(code.D/2))):=by rw[h2];ring
  have:code.K*(code.D/2)≤ g8/(code.K*code.D)*(code.K*(code.D/2)):=Nat.le_mul_of_pos_left _ ge1;have:qj*code.K*(code.D/2)=g8/(code.K*code.D)*(code.K*(code.D/2))+code.K*(code.D/2):=by dsimp[qj];ring
  omega
 have shi:g8≤ qj*code.K*code.D:=by have:=Nat.lt_div_mul_add J (a:=g8);dsimp[qj];nlinarith
 obtain ⟨st,sln,sbd,ssm⟩:=qdB c7 (qj*code.K) g8 slo shi
 let N:ℕ:=qj*code.K;let ps:ℤ:=ij+N;let zj (t:ℕ):=ctx.z (d.sign*(jj+((st.take t).sum:ℤ)));let g5:ℤ→ G:=fun i=>if i < ij then g6 i else if i< ps then zj (i-ij).toNat else vz d a0 (i-ps)
 have g9:∀ i:ℤ,0≤ i→ g5 (i+ps)=vz d a0 i:=fun i hi=>by dsimp[g5];rw[if_neg (by omega),if_neg (by omega)];congr 1;omega
 have h6:∀ i:ℤ,ij≤ i→ i≤ ps→ g5 i=zj (i-ij).toNat:=fun i h1 h2=>by
  by_cases h:i< ps;{dsimp[g5];rw[if_neg (by omega),if_pos h]};{rw[show i=0+ps by omega,g9 0 le_rfl];simp only[vz,zj,zero_add,show (ps-ij).toNat=N by omega,show st.take N=st by rw[show N=st.length from sln.symm];simp];congr 2;omega}
 have h7:∀ i:ℤ,i≤ ij→ g5 i=g6 i:=fun i hi=>by
  by_cases h:i < ij;{dsimp[g5];rw[if_pos h]};{rw[show i=ij by omega,h6 ij le_rfl (by omega)];simp[zj,je]}
 have h8:∀ j< N,code.D/2≤(st.take (j+1)).sum-(st.take j).sum∧(st.take (j+1)).sum-(st.take j).sum≤ code.D:=fun j hj=>by
  have hl:j< st.length:=by omega
  rw[List.take_add_one,List.getElem?_eq_getElem hl,Option.toList_some,List.sum_append,List.sum_singleton];have:=sbd st[j] (List.getElem_mem hl);omega
 have h9:∀ i:ℤ,0≤ i→ code.D/2≤ ctx.qH (g5 i) (g5 (i+1))∧ ctx.qH (g5 i) (g5 (i+1))≤ code.D∧(code.D/2:ℤ)≤ d.bus (g5 (i+1))-d.bus (g5 i):=fun i hi=>by
  by_cases h1:i+1≤ ij
  · rw[h7 i (by omega),h7 (i+1) h1];exact ⟨ci.step_lo i hi,ci.step_hi i hi,ci.h_step i hi⟩
  · by_cases h3:i< ps
    · rw[h6 i (by omega) (by omega),h6 (i+1) (by omega) (by omega),show (i+1-ij).toNat=(i-ij).toNat+1 by omega]
      have:=h8 (i-ij).toNat (by omega);simp only[zj,d.qe0,d.qec];omega
    · have e0:=g9 (i-ps) (by omega);have e1:=g9 (i+1-ps) (by omega)
      rw[show i-ps+ps=i by omega] at e0;rw[show i+1-ps+ps=i+1 by omega] at e1
      rw[e0,e1,show i+1-ps=(i-ps)+1 by omega];exact ⟨(qan d a0 0).step_lo _ (by omega),(qan d a0 0).step_hi _ (by omega),(qan d a0 0).h_step _ (by omega)⟩
 have cp:Qm d g5 0:=⟨fun i hi=>(h9 i hi).1,fun i hi=>(h9 i hi).2.1,fun i hi=>(h9 i hi).2.2⟩
 have f6:∀ i:ℤ,0≤ i→ Mc≤ d.bus (g5 i)-code.R:=fun i hi=>Mh _ (by have h:=rbg cp le_rfl hi;rw[h7 0 (by omega)] at h;omega)
 have f5:∀ t g,(d.step^[t] rem₀) g≠ z0 hn→ Mc≤ d.bus g:=fun t g hg=>le_trans M (bo t g hg).1
 let qp:ℕ:=qj+Tc+qs;let g7:ℕ:=(ts+P₀-qp%P₀)%P₀;let qb:ℕ:=((max Pm a0-a0).toNat)/code.D+1;let qe:ℕ:=qb+(A-(qs+qj+qb)%A)%A;have f7:A ∣ (qs+qj+qe):=by rw[show qs+qj+qe=(qs+qj+qb)+(A-(qs+qj+qb)%A)%A by dsimp[qe];omega];exact dA _ A B
 have f8:d.bus (g5 ps)=a0:=by have:=g9 0 le_rfl;simp only[zero_add] at this;rw[this];simpa using v4 d a0 0
 have f9:H0+code.L+code.K*code.D≤ a0:=by have Y:=bi ij;rw[je,d.qec] at Y;push_cast at k0;linarith only[k0,Y,Int.mul_nonneg (Nat.cast_nonneg code.K) d0,Int.mul_nonneg (Nat.cast_nonneg ij) d0]
 have g0:Qs d g5 ps rem₀ ps (d.step^[g7] rem₀) g7 Mc:=by simpa using eIt false (rcm cp (by positivity)) (fun t g hg=>⟨f5 t g hg,(bo t g hg).2⟩) (by rw[f8];exact f9) (f6 ps (by positivity)) g7
 have g1:Qs d g5 ps (d.step^[g7] rem₀) 0 rs qp Mc:=by
  have c9:d.step^[g7+qp] rem₀=rs:=by rw[← mp d.step rem₀ a2,mA ts qp P₀ hP₀,mp d.step rem₀ a2]
  have d1:ps=(qp:ℤ)*code.K:=by dsimp[ps,qp,ij,N];ring
  have go:∀ kk≤ qp,Qs d g5 ps (d.step^[g7] rem₀) (ps-kk*code.K) (d.step^[g7+kk] rem₀) kk Mc:=fun kk=>by
   induction kk with
   | zero=>intro _;simpa using qfc (f5 g7) (f6 ps (by positivity))
   | succ k ih=>
    intro hk;set pk:ℤ:=ps-(k+1:ℕ)*code.K;have d3:0≤ pk:=by linarith[imr (by exact_mod_cast hk:((k+1:ℕ):ℤ)≤ qp) (Nat.cast_nonneg code.K)]
    have d9:(code.K:ℤ)≤ ij:=by exact_mod_cast Nat.le_mul_of_pos_left code.K (show 1≤ Tc+qs by dsimp[qs];omega)
    have e2:H0+code.L+1001*code.R≤ d.bus (g5 (pk+code.K)):=by have:=rbg cp (by omega) (by linarith:(code.K:ℤ)≤ pk+code.K);rw[h7 code.K d9] at this;have h0:=bi code.K;rw[hK] at this h0 ⊢;push_cast at this h0 ⊢;linarith
    have e3:∀ j≤ code.K,H0+code.L+(code.K-j:ℕ)*code.D≤ d.bus (g5 (pk+(code.K-j:ℕ))):=fun j hj=>by
     by_cases hle:pk+(code.K-j:ℕ)≤ ij
     · rw[h7 _ hle];have h0:=bi (pk+(code.K-j:ℕ)).toNat;rw[show ((pk+(code.K-j:ℕ)).toNat:ℤ)=pk+(code.K-j:ℕ) by omega] at h0;have hle2:((code.K-j:ℕ):ℤ)≤ pk+(code.K-j:ℕ):=by omega
       linarith[imr hle2 d0]
     · have:=rbg cp (by omega) (by linarith:(ij:ℤ)≤ pk+(code.K-j:ℕ))
       rw[h7 ij le_rfl] at this;have h0:=bi ij;linarith[imr (Nat.cast_le.2 (le_trans (Nat.sub_le code.K j) (by exact_mod_cast d9:code.K≤ ij))) d0]
    have e4:=qdk (H:=H0) (rcm cp d3) (fun g hg=>(bo (g7+k) g hg).2) (fun g hg=>(bo (g7+k+1) g (by rwa[iterate_succ_apply'])).2) e3 e2;have e5:=eRd e4 (by omega) (f5 (g7+k)) (fun g hg=>f5 (g7+k+1) g (by rwa[iterate_succ_apply'])) (f6 _ (by omega)) (f6 _ d3);exact (ih (by omega)).trans (by rwa[show ps-(k:ℤ)*code.K=pk+code.K by push_cast [pk];ring,show g7+(k+1)=g7+k+1 by omega,iterate_succ_apply'])
  simpa[show ps-(qp:ℤ)*code.K=0 by linarith,c9] using go qp le_rfl
 have g2:=s3g ci cp h7 bi (fun g hg=>(bo ts g hg).2) (c4 ts).1 b7.fin
  (fun g hg=>by have:=b7.qcH g hg;rw[if_neg (by omega)] at this;dsimp[Tc];push_cast at this ⊢;linarith)
  V (fun b hb=>by linarith only[hb,M,k1,rZ,lZ,r0]) (vX (iS7 d)) rfl rfl (show wp+4*Tc*I+100*code.R+10≤ qs by dsimp[qs];omega)
 have g3:Qs d g5 (Tc*code.K) rf ij (d.step^[qs] rf) qs Mc:=by
  have go:∀ kk≤ qs,Qs d g5 (Tc*code.K) rf ((Tc+kk)*code.K) (d.step^[kk] rf) kk Mc∧ QX d g5 0 H0 m (Tc+kk) (d.step^[kk] rf):=fun kk=>by
   induction kk with
   | zero=>intro _;exact ⟨by simpa using qfc (fun g hg=>X 0 g hg) (f6 _ (by positivity)),⟨b7.fin,b7.lc,b7.qcH,b7.qdU⟩⟩
   | succ kk ih=>
    intro hk;obtain ⟨e5,hik⟩:=ih (by omega);set pk:ℤ:=(Tc+kk)*code.K;have d2:(Tc+kk)*code.K≤ ij:=Nat.mul_le_mul_right _ (by omega);obtain ⟨vT,F',hp',hinv',hm'⟩:=qcc cp (fun i hi=>by
     rw[zero_add,h7 i (by dsimp[ij];exact_mod_cast le_trans hi (Nat.mul_le_mul_right _ (by omega)))]
     exact le_of_eq (bi i).symm) hik none (by simp)
    have d6:¬ ∃ q,(d.step^[kk] rf) q≠ z0 hn∧ ctx.qH q (g5 (0+(Tc+kk)*code.K))≤ code.L+1000*code.R:=by
     have d7:=b8 kk;rw[zero_add] at d7 ⊢;rw[show ((Tc:ℤ)+kk)*code.K=(((Tc+kk)*code.K:ℕ):ℤ) by push_cast;rfl,h7 _ (by exact_mod_cast d2)]
     have heq:(((Tc+kk)*code.K:ℕ):ℤ)=(1+(dt:ℤ)+kk)*code.K:=(by simp[Tc]);rw[heq];exact d7
    have d8:vT=d.step (d.step^[kk] rf):=hm'.2.1 (by simp) d6;have d5:Qk d g5 (d.step^[kk] rf) pk (d.step^[kk+1] rf) ((Tc+(kk+1))*code.K) d.step (code.K+1):=
     (by simpa only[zero_add,pk,Nat.cast_add] using hp':Qk d g5 _ pk vT _ F' _).cast (by rw[d8,← iterate_succ_apply' d.step kk rf]) (by ring) hm'.1 rfl
    have d3:0≤ pk:=(by dsimp[pk];positivity);have d4:pk-(Tc+(kk+1))*code.K≤ code.K:=by dsimp[pk];linarith only[Nat.cast_nonneg (α:=ℤ) code.K]
    refine ⟨e5.trans (eRd d5 d4 (fun g hg=>X kk g hg) (fun g hg=>X (kk+1) g hg) (f6 pk d3) (f6 _ (by positivity))),?_⟩
    rw[d8,← iterate_succ_apply' d.step kk rf] at hinv';rwa[show Tc+(kk+1)=Tc+kk+1 by omega]
  simpa[ij] using (go qs le_rfl).1
 have g4:Qs d g5 ij (d.step^[qs] rf) ((Tc+qs+qj+qe)*code.K) rf (qj+qe) Mc:=by
  have e6:d.step^[qj+qe] (d.step^[qs] rf)=rf:=by rw[← iterate_add_apply,show qj+qe+qs=qs+qj+qe by omega,← mp d.step rf b9,Nat.mod_eq_zero_of_dvd f7];rfl
  have e7:Hf+code.L+code.K*code.D≤ d.bus (g5 ij):=by
   rw[h7 ij le_rfl];have h0:=bi ij;have e8:(db m+2*code.R)+code.K*code.D≤ qs*(code.K*code.D):=by
    have:=Nat.le_mul_of_pos_right (db m+2*code.R) (Nat.mul_pos (show 0< code.K by rw[hK];omega) c8)
    have:=Nat.mul_le_mul_right (code.K*code.D) (show db m+2*code.R+1≤ qs by dsimp[qs];omega);linarith
   have e9:(db m:ℤ)+2*code.R+code.K*code.D≤(qs:ℤ)*(code.K*code.D):=(by exact_mod_cast e8);have f0:(ij:ℤ)*code.D=(Tc*code.K*code.D:ℕ)+(qs:ℤ)*(code.K*code.D):=by dsimp[ij];ring
   dsimp[Hf];push_cast at f0 ⊢;linarith only[h0,e9,f0]
  have h:=eIt true (rcm cp (by omega))
   (fun t g hg=>⟨X (qs+t) g (by rwa[show qs+t=t+qs by omega,iterate_add_apply]),c2 (qs+t) g (by rwa[show qs+t=t+qs by omega,iterate_add_apply])⟩) e7 (f6 ij (by omega)) (qj+qe)
  rw[e6] at h;simpa[ij,show (Tc+qs+qj+qe:ℤ)*code.K=(Tc+qs:ℕ)*code.K+(qj+qe:ℕ)*code.K by push_cast;ring] using h
 let pe:ℤ:=(Tc+qs+qj+qe)*code.K;have f1:pe-ps=(qe:ℤ)*code.K:=by dsimp[pe,ps,ij,N];ring
 have f2:ps≤ pe:=by linarith[Int.mul_nonneg (Nat.cast_nonneg qe) (Nat.cast_nonneg code.K)]
 have f4:=eSh (pts₂:=vz d a0) (c:=ps) (sh:=-ps) (fun i hi=>by have:=g9 (i-ps) (by omega);rwa[show i-ps+ps=i by omega,sub_eq_add_neg] at this) le_rfl f2 (((g0.trans g1).trans g2).trans (g3.trans g4));refine ⟨g7+qp+Tc+(qs+(qj+qe)),pe-ps,by linarith,by simpa[sub_eq_add_neg,Nat.add_assoc] using f4,?_⟩
 rw[v4,f1];have f3:=qG Pm a0 code.D c8;have ge1:(qb:ℤ)*code.D≤(qe:ℤ)*code.D:=imr (by dsimp[qe];exact_mod_cast Nat.le_add_right _ _) d0
 have ge2:(qe:ℤ)*code.D≤(qe:ℤ)*code.K*code.D:=by nlinarith[Int.mul_nonneg (Nat.cast_nonneg qe) d0,show (1:ℤ)≤ code.K by omega]
 linarith only[f3,ge1,ge2]
private lemma qdh (_htor:∀ g:G,IsOfFinOrder g) (_aut:QI ctx n hn) (d:Qc lay) (a:∃ db:ℕ→ℕ,∀ Q:G→ Fin n,Qb hn Q→ ∃ P:ℕ,0< P∧ d.step^[P] Q=Q∧ ∀ t g,(d.step^[t] Q) g≠ z0 hn→∃ q,Q q≠ z0 hn∧ ctx.qH g q≤ db (qL hn Q)) :∀ m:ℕ,∀ Q:G→ Fin n,Qb hn Q→ qL hn Q=m→ ∃ (c e:ℤ),e≤ 0∧∀ (f j:ℤ),c≤ j→ ∃ k:ℕ,∀ T:ℕ,k≤ T→ ∃ (l:ℤ),0≤ l∧ Qs d (vz d j) 0 Q l (qS hn) T e∧ f≤ d.bus (vz d j l):=by
 intro m;induction m with
 | zero=>
  intro Q hf b;obtain rfl:Q=qS hn:=qdW hf b
  have ⟨_,_,_,_,hD0,_,_,_,_,hK⟩:=cc (code:=code);refine ⟨code.L,0,le_rfl,fun S V ha=>?_⟩
  set U:ℕ:=((max S V-V).toNat)/code.D+1;have o:∀ t,d.step^[t] (qS hn)=qS hn:=fun t=>by induction t with | zero=>rfl | succ t ih=>rw[iterate_succ_apply',ih];exact d.qeI
  have r:∀ (R:Bool) (p₀:ℤ),0≤ p₀→∀ t:ℕ,Qs d (vz d V) p₀ (qS hn) (if R then p₀+t*code.K else p₀) (qS hn) t 0:=fun R p₀ hp₀ t=>by
   have h:=eIt R (H:=-(code.K*code.D:ℤ)) (M:=0) (rcm (qan d V 0) hp₀)
    (fun s g hg=>(hg (by rw[o s];rfl)).elim) (by linarith[rbg (qan d V 0) le_rfl hp₀,v4 d V 0])
    (by linarith[rbg (qan d V 0) le_rfl hp₀,v4 d V 0]) t
   rwa[o t] at h
  refine ⟨U,fun T hT=>⟨U*code.K,by positivity,by
   have h1:=r true 0 le_rfl U;have h2:=r false (U*code.K) (by positivity) (T-U);simp only[↓reduceIte,zero_add,Bool.false_eq_true] at h1 h2;simpa[show U+(T-U)=T by omega] using h1.trans h2,?_⟩⟩
  rw[v4];have u:=qG S V code.D hD0;have v:(U:ℤ)*code.D≤(U:ℤ)*code.K*code.D:=by nlinarith[Int.mul_nonneg (Nat.cast_nonneg U) (Nat.cast_nonneg code.D),show (1:ℤ)≤ code.K by rw[hK];norm_num]
  linarith
 | succ m ih=>
  intro Q hf b
  obtain ⟨Y,M1,rf,w,x,y,z⟩:=qez d a Q hf b
  obtain ⟨Z,M2,_,A⟩:=ih rf w x
  refine ⟨max Y Z,min M1 M2,le_trans (min_le_left _ _) y,fun S V ha=>?_⟩
  obtain ⟨T1,W,E,B,F⟩:=z V (max Z V) (le_trans (le_max_left _ _) ha)
  obtain ⟨T2,C⟩:=A S (d.bus (vz d V W)) (le_trans (le_max_left _ _) F)
  refine ⟨T1+T2,fun T hT=>?_⟩
  obtain ⟨X,I,C',J⟩:=C (T-T1) (by omega)
  have N:=eMM (eSh (fun i _=>by simp[vz,d.qec];congr 1;ring:∀ i:ℤ,0≤ i→ vz d (d.bus (vz d V W)) i=vz d V (i+W)) le_rfl I C') (min_le_right M1 M2)
  exact ⟨X+W,by omega,by have:=(eMM B (min_le_left M1 M2)).trans (by simpa[zero_add] using N);rwa[show T1+(T-T1)=T by omega] at this,by simp only[v4] at J ⊢;linarith⟩
section
open Function Set Finset Nat Int Qc
private noncomputable def ov (sep:G->Prop)(x y:G->Fin n):G->Fin n:=fun g=>if sep g then x g else y g
private lemma oS {f:(G->Fin n)->(G->Fin n)}{rad:ℕ}(hf:Qh ctx f rad)
 {bus:G->ℤ}(hl:∀u v,(bus u-bus v).natAbs<=ctx.qH u v){x y:G->Fin n}{A B:ℤ}
 (hs:B+(2*rad:ℤ)< A) (hx:∀g,x g≠ z0 hn->A<=bus g) (hy:∀g,y g≠ z0 hn->bus g<=B):
 f (ov (fun g=>B+(rad:ℤ)+1<=bus g) x y)=ov (fun g=>B+(rad:ℤ)+1<=bus g) (f x) (f y):=by
 set m:ℤ:=B+(rad:ℤ)+1;funext g;by_cases hm:m<=bus g
 · simp[ov,hm,↓reduceIte];exact hf _ x g fun u hu=>by
    rw[mB] at hu;have:=hl g u;by_cases hu':m<=bus u;· simp[ov,hu']
    have:y u=z0 hn:=by by_contra h;have:=hy u h;omega
    have:x u=z0 hn:=by by_contra h;have:=hx u h;omega
    simp[ov,hu',‹y u=z0 hn›,‹x u=z0 hn›]
 · simp[ov,hm,↓reduceIte];exact hf _ y g fun u hu=>by
    rw[mB] at hu;have:=hl u g;by_cases hu':m<=bus u
    · have:x u=z0 hn:=by by_contra h;have:=hx u h;rw[dC] at hu;omega
      have:y u=z0 hn:=by by_contra h;have:=hy u h;omega
      simp[ov,hu',‹x u=z0 hn›,‹y u=z0 hn›]
    simp[ov,hu']
private lemma oI {f:(G->Fin n)->(G->Fin n)}{rad:ℕ}(hf:Qh ctx f rad)
 {bus:G->ℤ}(hl:∀u v,(bus u-bus v).natAbs<=ctx.qH u v) (T:ℕ){x y:G->Fin n}{A B:ℤ}
 (hs:B+(2*rad:ℤ)< A) (hx:∀t≤ T,∀g,(f^[t] x) g≠ z0 hn->A<=bus g) (hy:∀t≤ T,∀g,(f^[t] y) g≠ z0 hn->bus g<=B):
 f^[T] (ov (fun g=>B+(rad:ℤ)+1<=bus g) x y)=ov (fun g=>B+(rad:ℤ)+1<=bus g) (f^[T] x) (f^[T] y):=by
 induction T generalizing x y with
|zero=>rfl
|succ T ih=>
  rw[iS,oS hf hl hs (by simpa using hx 0 (zero_le _)) (by simpa using hy 0 (zero_le _))];simpa[iS] using ih (x:=f x) (y:=f y) (fun t ht=>by simpa[iS] using hx (t+1) (by omega)) (fun t ht=>by simpa[iS] using hy (t+1) (by omega))
private lemma pE {d:Qc lay}{pts:ℤ->G}{p:ℤ}{x:G->Fin n}
 (h:Qj d (qS hn) pts p x) (h0:qI code x pts p 0=v6 ctx code):
 Qj d (qS hn) pts p (d.Qx x)/\∀m,qI code (d.Qx x) pts p m=qI code x pts p m:=
 let hE:=h.Q9 (H:=d.bus (pts p)-code.L) (fun _ h=>(h rfl).elim) (by omega) (fun _ h=>(h rfl).elim) fun _=>by rw[h0];exact⟨rfl,rfl⟩
 ⟨by simpa[d.V2] using hE.1,hE.2.1⟩
private lemma Q0 {d:Qc lay}{pts:ℤ->G}{p:ℤ}{x:G->Fin n}
 (h:Qj d (qS hn) pts p x) (ht:∀m:ℤ,-1<=m->m< code.W->qI code x pts p m=v6 ctx code):
 Qj d (qS hn) pts p (lay.P x)/\∀m,qI code (lay.P x) pts p m=qI code x pts p m:=by
 have hW:=(cc (code:=code)).2.2.2.2.2.2.2.2.1;have⟨hP,Pt⟩:=h.qbH (fun m h1 h2=>by rw[ht m (by omega) h2];rfl) (fun v hv=>(vd code v hv).elim)
  (fun v _ hv=>(vd code v hv).elim) (fun v hv=>(vd code v (by rwa[lay.Vq] at hv)).elim)
  (by rw[ht 0 (by omega) (by rw[hW];norm_num)];rfl) (by rw[ht 1 (by omega) (by rw[hW];norm_num)];rfl)
 exact⟨by simpa[lay.Vq] using hP,Pt⟩
private lemma pS {d:Qc lay}{pts:ℤ->G}{p:ℤ}{x:G->Fin n}
 (hs:Qj d (qS hn) pts p x) (ht:∀m,Ql d m->qI code x pts p m=v6 ctx code):
 ∀k,Qj d (qS hn) pts p (d.step^[k] x)/\∀m,Ql d m->qI code (d.step^[k] x) pts p m=v6 ctx code:=fun k=>by
 let d0:=v6 ctx code;let zC:=qS (G:=G) hn;let OK (z:G->Fin n):Prop:=Qj d zC pts p z/\∀m,Ql d m->qI code z pts p m=d0;have hW:=(cc (code:=code)).2.2.2.2.2.2.2.2.1;have hd:=d.qdo;have sW:∀m:ℤ,-1<=m->m< code.W->Ql d m:=fun m h1 h2=>by simp only[Ql];rcases hd with h|h<;>simp[h,hW]<;>omega
 have sh:∀{m},Ql d m->Ql d (m+d.qM):=fun hm=>by simp only[Ql] at hm ⊢;rcases hd with h|h<;>simp[h,hW] at hm ⊢<;>omega
 have h1:∀y,OK y->OK (d.step y):=fun y ⟨sy,ty⟩=>by
  have⟨hE,Et⟩:=pE sy (ty 0 (sW 0 (by omega) (by rw[hW];norm_num)));have⟨S0,S0t⟩:=hE.qbG;let W (j:ℕ):=d.QD^[j] (d.QA (d.Qx y));have hM:∀j,OK (W j):=fun j=>by
   induction j with
  |zero=>exact⟨by simpa[W,d.Q4] using S0,fun m hm=>by dsimp[W];rw[S0t m,Et _,ty _ (sh hm)]⟩
  |succ j ih=>
    have⟨hP,Pt⟩:=Q0 ih.1 (fun m a b=>ih.2 m (sW m a b));have⟨hS,St⟩:=hP.qbG;exact⟨by simpa[W,iS',QD,d.Q4] using hS,fun m hm=>by rw[show W (j+1)=d.QD (W j) from iS' d.QD j _,QD,St m,Pt _,ih.2 _ (sh hm)]⟩
  exact hM code.K
 induction k with | zero=>exact⟨hs,ht⟩|succ k ih=>rw[iS'];exact h1 _ ih
private lemma pF {pts:ℤ->G}{p:ℤ}{x:G->Fin n}(hs:Qj (vQ lay) (qS hn) pts p x)
 (ht:∀m,Ql (vQ lay) m->qI code x pts p m=v6 ctx code):
 ∀k,Qj (vQ lay) (qS hn) pts p (lay.Qt^[k] x)/\∀m,Ql (vQ lay) m->qI code (lay.Qt^[k] x) pts p m=v6 ctx code:=fun k=>by
 let d0:=v6 ctx code;let zC:=qS (G:=G) hn;let d:=vQ lay;let OK (z:G->Fin n):Prop:=Qj d zC pts p z/\∀m,Ql d m->qI code z pts p m=d0;have hW:=(cc (code:=code)).2.2.2.2.2.2.2.2.1;have hK:=(cc (code:=code)).2.2.2.2.2.2.2.2.2;have h1:∀y,OK y->OK (lay.Qt y):=fun y ⟨sy,ty⟩=>by
  let Q (j:ℕ):=(lay.P∘lay.QG)^[j] y;have PS:∀j:ℕ,Qj d zC pts p (Q j)/\∀m:ℤ,m< code.W+j*(10*code.W)->qI code (Q j) pts p m=d0:=fun j=>by
   induction j with
  |zero=>exact⟨sy,fun m hm=>ty m (by simp[Ql,d,vQ,hW];omega)⟩
  |succ j ih=>
    rw[show Q (j+1)=lay.P (lay.QG (Q j)) from iS' (lay.P∘lay.QG) j y];have⟨hS,St⟩:=ih.1.qbG;have S':Qj d zC pts p (lay.QG (Q j)):=by rwa[d.Q4] at hS
    have tr:∀m:ℤ,m< code.W+(j+1)*(10*code.W)->qI code (lay.QG (Q j)) pts p m=d0:=
     fun m hm=>by change qI code (d.QA _) pts p m=_;rw[St m,ih.2 _ (by simp[d,vQ] at *;linarith)]
    have:(0:ℤ)<=(j:ℤ)*(10*code.W):=by positivity
    have⟨hP,Pt⟩:=Q0 S' (fun m _ h2=>tr m (by linarith));exact⟨hP,fun m hm=>by rw[Pt m];exact tr m hm⟩
  have⟨Ks,tK⟩:=PS code.K;have⟨SK,tS⟩:=Ks.qbG;have SK':Qj d zC pts p (lay.QG (Q code.K)):=by rwa[d.Q4] at SK
  have tSK:∀m:ℤ,m< code.W+(code.K+1)*(10*code.W)->qI code (lay.QG (Q code.K)) pts p m=d0:=
   fun m hm=>by change qI code (d.QA _) pts p m=_;rw[tS m,tK _ (by simp[d,vQ] at *;linarith)]
  have⟨hE,Et⟩:=pE SK' (tSK 0 (by rw[hW];positivity));rw[lay.QZ];exact⟨hE,fun m hm=>by change qI code (d.Qx _) pts p m=_;rw[Et m,tSK m (by simp[Ql,d,vQ,hW] at hm;rw[hK,hW];push_cast at hm ⊢;linarith)]⟩
 induction k with | zero=>exact⟨hs,ht⟩|succ k ih=>rw[iS'];exact h1 _ ih
private lemma bF {d:Qc lay}{S:Finset G}{rem:G->Fin n}{a:ℤ}{tape:ℤ->Vc ctx code}
 (hf:Qb hn rem) (hs:∀g,rem g≠ z0 hn->g∈S) (tk:∀m,RecOk (code:=code) (tape m))
 (ha:S.fold max 0 d.bus+code.L+50*code.D+100*code.R<=a):
 Qj d rem (vz d a) 0 (qaA rem (vz d a) 0 tape)/\∀m,qI code (qaA rem (vz d a) 0 tape) (vz d a) 0 m=tape m:=by
 have⟨_,hR,_,_,_,hRD,hL,_,_,_⟩:=cc (code:=code);have hc:=qan d a 0;have hb0:d.bus (vz d a 0)=a:=by simpa using v4 d a 0
 exact qbu hc hf tk
  (fun i hi=>bZ hc le_rfl hi (fun g hg=>qat S d.bus g (hs g hg)) (by omega:_+(22*code.R:ℕ)< d.bus (vz d a 0)))
  (fun v hv i hi=>by
   have⟨q,hq,hl⟩:=code.jO rem rem v (by simp) (fS hv);rw[mB] at hq;have:=qat S d.bus q (hs q hl);have:=d.vq v q;exact sB hc le_rfl hi (show d.bus v<=S.fold max 0 d.bus+code.r by omega) (by omega))
set_option maxHeartbeats 400000 in
theorem qb5 {G:Type}[Group G] (htor:∀g:G,IsOfFinOrder g)
 (ctx:Qa G){n:ℕ}{hn:2<=n}(aut:QI ctx n hn)
 (code:Qn ctx n hn) (layers:Qg ctx code):IsTopologicallyMixing layers.F:=by
 intro U V hU hV ⟨u0,hu0⟩ ⟨v0,hv0⟩;rw[isOpen_pi_iff] at hU hV;have⟨A,sU,hsU,hAU⟩:=hU u0 hu0;have⟨B,sV,hsV,hBV⟩:=hV v0 hv0;classical
 have⟨_,_,_,_,_,hRD,hL,_,hW,hK⟩:=cc (code:=code);have:(100*code.R:ℤ)< code.D:=cast_lt.2 hRD;have:(code.L:ℤ)=100*code.D:=by exact_mod_cast hL
 let FL:=Qb (G:=G) hn;let lC:=qL (G:=G) hn;let rT:=qI code;let d0:=v6 ctx code;let zC:=qS (G:=G) hn;let FB:=code.qA;let F0:=layers.VK;let b0s:=ctx.qcP;let Po:=layers.P;let Si:=layers.QG;let dP:=qc4 layers;let dN:=vQ layers;let sN:=dN.QA;let mN:=dN.QD;let F:=layers.F;let Fi:=layers.Qt;let bP:=ctx.vL;let bN:=ctx.vG;let Z:=z0 hn;let rP:G->Fin n:=fun g=>if g∈A then u0 g else Z;let rN:G->Fin n:=fun g=>if g∈B then v0 g else Z
 have s1:∀g,rP g≠ Z->g∈A:=fun g h=>by by_contra h';exact h (by simp[rP,h'])
 have s2:∀g,rN g≠ Z->g∈B:=fun g h=>by by_contra h';exact h (by simp[rN,h'])
 have f1:FL rP:=A.finite_toSet.subset fun g hg=>mem_coe.2 (s1 g hg);have f2:FL rN:=B.finite_toSet.subset fun g hg=>mem_coe.2 (s2 g hg)
 let N0:=mN^[code.K] (sN rN);have f3:FL N0:=by
  have hM:∀k y,FL y->FL (mN^[k] y):=fun k=>by
   induction k with | zero=>exact fun _ h=>h|succ k ih=>exact fun y h=>by rw[iS];exact ih _ ((dN.VF _ (layers.Qr y h).1).1)
  exact hM code.K _ (dN.VF rN f2).1
 have⟨HP,MP,_,EP⟩:=qdh htor aut dP (qcl htor aut layers) (lC rP) rP f1 rfl;have⟨HN,MN,_,EN⟩:=qdh htor aut dN (qdE htor aut layers) (lC N0) N0 f3 rfl;let eP:=min MP (A.fold min 0 bP);let eN:=min (MN-(code.L+2*code.R)) (min (B.fold min 0 bN) 0);have:eN<=0:=(min_le_right _ _).trans (min_le_right _ _);let BP:=max 0 (max (-eN) (B.fold max 0 bP));let BN:=max 0 (max (-eP) (A.fold max 0 bN))
 let PP:ℤ:=BP+code.R+2*layers.qel+1;let PN:ℤ:=BN+code.R+2*layers.qel+1;let qP:=A.fold max 0 bP+code.L+2*code.K*code.D+50*code.D+100*code.R;let qN:=B.fold max 0 bN+code.L+2*code.K*(code.D+3*code.R)+50*code.D+100*code.R;let aP:ℤ:=max (max HP code.L) qP;let aN:ℤ:=max (max HN code.L) qN;have kP:=le_max_right (max HP code.L) qP;have kN:=le_max_right (max HN code.L) qN;dsimp[qP,qN] at kP kN;have:(0:ℤ)<=2*(code.K:ℤ)*code.D:=by positivity
 have:(0:ℤ)<=2*(code.K:ℤ)*(code.D+3*code.R):=by positivity
 have⟨TP,TP1⟩:=EP PP aP ((le_max_left _ _).trans (le_max_left _ _));have⟨TN,TN1⟩:=EN PN aN ((le_max_left _ _).trans (le_max_left _ _));let tP:=vz dP aP;let tN:=vz dN aN;have⟨pN,_,r1,gN⟩:=TN1 TN le_rfl;have⟨fN1,b1,b3,_,_,_,x1⟩:=r1 (fun _=>d0) (fun _=>vI);have b4:∀m:ℤ,code.W<=m->fN1 m=d0:=fun m hm=>
  b3 (fun _ _=>rfl) m (by change ¬(if 0<=-(10*(code.W:ℤ)) then -1<=m else m< code.W);rw[hW];norm_num;omega)
 let xN:=qaA rN tN 0 (fun m=>fN1 (m-(code.K+1)*dN.qM))
 have n0:=bF (d:=dN) (tape:=fun m=>fN1 (m-(code.K+1)*dN.qM)) f2 s2 (fun _=>b1 _) (by change B.fold max 0 bN+code.L+50*code.D+100*code.R<=aN;linarith);let X0:=mN^[code.K] (sN xN);have X0s:Qj dN N0 tN 0 X0/\∀m,Ql dN m->rT X0 tN 0 m=fN1 m:=by
  have chN:=qan dN aN 0;have hN0:dN.bus (tN 0)=aN:=by simpa using v4 dN aN 0
  have S0:=n0.1.qbG;let mb:=B.fold max 0 bN;let ds:ℤ:=code.D+3*code.R
  let fN (j:ℕ):=mN^[j] (sN rN);let gN (j:ℕ):=mN^[j] (sN xN);have Ms:∀j,j<=code.K->(∀g,fN j g≠ Z->bN g<=mb+2*code.R+j*ds)/\Qj dN (fN j) tN 0 (gN j)/\
   ∀m,qI code (gN j) tN 0 m=fN1 (m+((code.K-j:ℕ):ℤ)*(10*code.W)):=fun j=>by
   induction j with
  |zero=>exact fun _=>⟨fun g hg=>by
      dsimp[fN] at hg;by_cases he:sN rN g=rN g;· have:=qat B bN g (s2 g (he▸hg));simp[mb];omega
      · have⟨q,hl,_⟩:=qcy dN rN g hg;have:=qat B bN q (s2 q hl);have:=dN.vq g q;simp[dN,vQ,mb,bN] at *;omega,
     S0.1,fun m=>by dsimp[gN,sN];rw[S0.2 m,n0.2 _];exact congrArg fN1 (by simp[dN,vQ];ring)⟩
  |succ j ih=>
    intro hj;have⟨bd,st,rt⟩:=ih (by omega);have ri:∀m:ℤ,0<=m->qI code (gN j) tN 0 m=d0:=fun m h=>by
     rw[rt m];exact b4 _ (by have:(1:ℤ)<=((code.K-j:ℕ):ℤ):=(by omega);have:(0:ℤ)<=10*code.W:=(by positivity);nlinarith)
    have bs:∀v,code.jE (fN j) v->dN.bus v<=mb+2*code.R+j*ds+code.R:=fun v hv=>by
     have⟨q,hq,hl⟩:=code.jO (fN j) (fN j) v (by simp) hv;rw[mB] at hq
     have:=bd q hl;have:=dN.qa1 v q;have:(ctx.qH q v:ℤ)<=code.r:=cast_le.2 (by rw[dC];exact hq);simp[dN,vQ,bN,mb,ds] at *;omega
    have jK:(j:ℤ)*ds<=(code.K:ℤ)*ds:=mul_le_mul_of_nonneg_right (by omega) (by dsimp[ds];positivity);have d0z:(0:ℤ)<=ds:=by dsimp[ds];positivity
    have K1:ds<=(code.K:ℤ)*ds:=by rw[hK];push_cast;linarith
    have lw:∀v,FB (fN j) v->dN.bus v<=dN.bus (tN 0)+10*code.J:=fun v hv=>by
     have:=bs v (fS hv);rw[hN0];dsimp[ds,mb] at *;linarith [Int.natCast_nonneg code.J]
    have mw:∀v w,FB (fN j) v->ctx.qH v w<=code.D->∀i,0<=i->50*code.D< ctx.qH w (tN i):=fun v w hv _ i hi=>
     sB chN le_rfl hi (by have:=bs v (fS hv);have:=dN.qa1 w v;exact show dN.bus w<=mb+2*code.R+j*ds+code.R+code.D by omega) (by rw[hN0];dsimp[ds,mb] at *;linarith)
    have sp:∀v,FB (Po (fN j)) v->∀i,0<=i->50*code.D< ctx.qH v (tN i):=fun v hv i hi=>
     sB chN le_rfl hi (Q5 bs (fS hv)) (by rw[hN0];dsimp[ds,mb] at *;linarith)
    have⟨hP,Pt⟩:=st.qbH (fun m a _=>by rw[ri m (by omega)];rfl) lw mw sp (by rw[ri 0 le_rfl];rfl) (by rw[ri 1 (by omega)];rfl);have⟨hS,St⟩:=hP.qbG;exact⟨fun g hg=>by rw[show fN (j+1)=mN (fN j) from iS' mN j _] at hg;have⟨a,ha,_⟩:=qdw dN (fN j) g hg;have:=bd a ha;have:=dN.vq g a;simp[dN,vQ,bN,ds] at *;linarith,
     by simpa[fN,gN,iS',QD] using hS,
     fun m=>by rw[show gN (j+1)=dN.QA (Po (gN j)) from iS' mN j _,St m,Pt _,rt _];exact congrArg fN1 (by simp[dN,vQ];push_cast [show code.K-j=code.K-(j+1)+1 by omega];ring)⟩
  have⟨_,sK,rK⟩:=Ms code.K le_rfl;exact⟨sK,fun m _=>by simpa using rK m⟩
 have⟨n1,n2,n3⟩:=x1 _ X0s.1 X0s.2;have n4:Qj dN (zC) tN pN (Fi^[TN + 1] xN)/\∀m,Ql dN m->rT (Fi^[TN + 1] xN) tN pN m=d0:=by
  change Qj dN (zC) tN pN (layers.Qt^[TN + 1] xN)/\_;rw[revDir_finv_succ];have cj:X0=Si ((Po∘Si)^[code.K] xN):=(qcI Si Po code.K xN).symm;have⟨hE,Et⟩:=pE (cj▸n1) (cj▸n2 0 (by simp[Ql,dN,vQ,hW]));exact⟨hE,fun m h=>(Et m).trans (cj▸n2 m h)⟩
 refine⟨TP+TN+1,fun m hm=>?_⟩;set s:=m-(TP+TN+1);have⟨pP,_,r2,gP⟩:=TP1 (TP+s) (by omega);have⟨fP1,b2,_,_,_,_,x2⟩:=r2 (fun _=>d0) (fun _=>vI)
 let xP:=qaA rP tP 0 fP1;have p0:=bF (d:=dP) f1 s1 b2 (by change A.fold max 0 bP+code.L+50*code.D+100*code.R<=aP;linarith);have⟨p1,p2,p3⟩:=x2 xP p0.1 (fun m _=>p0.2 m);let yP:=F^[TP + s] xP;let yN:=Fi^[TN + 1] xN;have fq:dP.step=F:=funext qbP;have uP:∀r g,(F^[r] yP) g≠ Z->PP-code.R<=bP g:=fun r g hg=>
  qbl (pS (by simpa[fq] using p1) (by simpa[fq] using p2) r).1 (fun _ h=>(h rfl).elim) (by change PP-code.R<=bP (tP pP)-code.R;change PP<=bP (tP pP) at gP;omega) g (by rwa[fq])
 have uN:∀r g,(Fi^[r] yN) g≠ Z->PN-code.R<=bN g:=fun r g hg=>
  qbl (pF n4.1 n4.2 r).1 (fun _ h=>(h rfl).elim) (by change PN-code.R<=bN (tN pN)-code.R;change PN<=bN (tN pN) at gN;omega) g hg
 have lP:∀t≤ TP+s,∀g,(F^[t] xP) g≠ Z->eP<=bP g:=fun t ht g hg=>(min_le_left _ _).trans (p3 t ht g (by rwa[fq]));have lN:∀t≤ TN+1,∀g,(Fi^[t] xN) g≠ Z->eN<=bN g:=fun t ht g hg=>by
  cases t with
 |zero=>
   by_cases hc:qaV code tN 0 g
   · have⟨i,hi,gi⟩:=hc;rw[mB] at gi;have:=dN.vq (tN i) g;have:=(qan dN aN 0).qbp le_rfl hi
     have:=mul_nonneg (show (0:ℤ)<=i-0 by omega) (cast_nonneg (code.D/2))
     have:dN.bus (tN 0)=aN:=by simpa using v4 dN aN 0
     have:(code.L:ℤ)<=aN:=(le_max_right _ _).trans (le_max_left _ _);change eN<=dN.bus g;linarith
   · exact (min_le_right _ _).trans ((min_le_left _ _).trans (qeo B bN g (s2 g (by rwa[← n0.1.agr g hc]))))
 |succ t=>
   have sub:=revDir_finv_succ (lay:=layers) t xN;rw[qcI layers.QG layers.P code.K xN] at sub;rw[sub] at hg;set z:=dN.step^[t] (X0);change (dN.Qx z) g≠ Z at hg
   by_cases he:dN.Qx z g=z g
   · exact (min_le_left _ _).trans (by change MN-(code.L+2*code.R)<=dN.bus g;have h1:=n3 t (by omega) g (by change z g≠ Z;rwa[← he]);omega)
   · have⟨q,hq,_⟩:=dN.Vv he;have:=n3 t (by omega) q hq;have:=dN.vO q g;rw[dC] at this
     exact (min_le_left _ _).trans (by change MN-(code.L+2*code.R)<=dN.bus g;omega)
 let mP:ℤ:=BP+layers.qel+1;let mN:ℤ:=BN+layers.qel+1;let zM:=ov (fun g=>mP<=bP g) yP yN
 have fz:F^[TN + 1] zM=ov (fun g=>mP<=bP g) (F^[TN + 1] yP) xN:=by
  have h:=oI layers.VN ctx.v9 (TN+1) (A:=PP-code.R) (B:=BP) (by dsimp[PP];omega) (fun r _=>uP r)
   (fun r hr g hg=>by have:=lN (TN+1-r) (by omega) g (iF F0 hr xN▸hg);have:=b0s g;dsimp[BP,bP,bN] at *;omega)
  rw[iI F0 (TN+1) xN] at h;exact h
 have bz:Fi^[TP + s] zM=ov (fun g=>mN<=bN g) (Fi^[TP + s] yN) xP:=by
  have ov1:zM=ov (fun g=>mN<=bN g) yN yP:=by
   funext g;simp[zM,ov];have:=le_max_left 0 (max (-eN) (B.fold max 0 bP));have:=le_max_left 0 (max (-eP) (A.fold max 0 bN))
   by_cases h1:mP<=bP g<;>by_cases h2:mN<=bN g
   · exfalso;have:=b0s g;dsimp[mP,mN,BP,BN] at h1 h2;linarith
   · simp[h1,h2]
   · simp[h1,h2]
   · have hp:yP g=Z:=by by_contra h;have:=uP 0 g h;dsimp[PP,BP] at *;linarith
     have hn':yN g=Z:=by by_contra h;have:=uN 0 g h;dsimp[PN,BN] at *;linarith
     simp[h1,h2,hp,hn']
  rw[ov1];have h:=oI layers.Vi ctx.qaa (TP+s) (A:=PN-code.R) (B:=BN) (by dsimp[PN];omega) (fun r _=>uN r)
   (fun r hr g hg=>by have:=lP (TP+s-r) (by omega) g (iF layers.Q8 hr xP▸hg);have:=b0s g;dsimp[BN,bP,bN] at *;omega)
  rw[iI layers.Q8 (TP+s) xP] at h;exact h
 refine⟨Fi^[TP + s] zM,hAU fun g hg=>?_,hBV fun g hg=>?_⟩
 · have bg:bN g< mN:=by have:=qat A bN g hg;dsimp[mN,BN];omega
   have nc:=nC (qan dP aP 0) (qat A bP g hg) (by rw[show dP.bus (vz dP aP 0)=aP by simpa using v4 dP aP 0];dsimp[dP,qc4,bP] at *;linarith);rw[bz];simp only[ov,not_le.2 bg,↓reduceIte];dsimp[xP];rw[p0.1.agr g nc];simp[rP,mem_coe.1 hg];exact (hsU g hg).2
 · have fm:F^[m] (Fi^[TP + s] zM)=F^[TN + 1] zM:=by rw[show m=(TN+1)+(TP+s) by omega,iterate_add_apply,iI F0]
   have bg:bP g< mP:=by have:=qat B bP g hg;dsimp[mP,BP];omega
   have nc:=nC (qan dN aN 0) (qat B bN g hg) (by rw[show dN.bus (vz dN aN 0)=aN by simpa using v4 dN aN 0];dsimp[dN,vQ,bN] at *;linarith);rw[fm,fz];simp only[ov,not_le.2 bg,↓reduceIte];dsimp[xN];rw[n0.1.agr g nc];simp[rN,mem_coe.1 hg];exact (hsV g hg).2
theorem qcK {G:Type}[Group G] (htor:∀g:G,IsOfFinOrder g)
 (ctx:Qa G){n:ℕ}{hn:2<=n}(aut:QI ctx n hn)
 (code:Qn ctx n hn) (layers:Qg ctx code):
 Continuous layers.F/\(∀g x,layers.F (shift g x)=shift g (layers.F x))/\IsTopologicallyMixing layers.F:=
 ⟨layers.VU,layers.V6,qb5 htor ctx aut code layers⟩
end
end Core
end OMA.MO364509.Qaf
theorem OMA.solution : type_of% @OMA.S_mo_364509.main :=
  OMA.MO364509.Qab.qcL fun n hn G _ hfg hinf htor =>
    letI : Infinite G:=hinf
    let ctx:=OMA.MO364509.Qab.qdG G hfg
    let aut:=OMA.MO364509.Qab.qdm ctx n hn
    let code:=OMA.MO364509.Qah.qeu ctx n hn
    let lay:=OMA.MO364509.Qag.qen ctx code
    ⟨lay.F,OMA.MO364509.Qaf.qcK htor ctx aut code lay⟩
