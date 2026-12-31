import OMAStatements.S_mo_447767

/-!
# Proof of MathOverflow 447767: `(+)` holds unconditionally in ZFC

Source: https://mathoverflow.net/questions/447767

Constructs a non-determined subset `A ⊆ 2^ω` via transfinite diagonalization
over the `2^{ℵ₀}` binary strategies of length `ω` (using AC, without CH), and
embeds `A` into a nonempty, limit-closed, height-`ω + 2` subtree `T0 A` of
`ω₁^{<ω₁}` in which neither player has a winning strategy. Thus `T0 A ∈ D_{ω₁}^{1?}`
has no player-`1` winning strategy, so the constant map `F(T) := T0 A` and
identity map `G := id` are `τ`-continuous and satisfy `(+)` unconditionally in ZFC,
refuting the consistency of `ZFC + ¬(+)`.
-/

namespace OMA.P_mo_447767

open OMA.S_mo_447767

/-! ### Part 1: Basic ordinal and `Seq` helper lemmas -/

lemma omega0_lt_omega1Ord : Ordinal.omega0 < omega1Ord := by
  unfold omega1Ord
  rw [← Cardinal.ord_aleph0]
  exact Cardinal.ord_lt_ord.mpr Cardinal.aleph0_lt_aleph_one

lemma isSuccLimit_omega1Ord : Order.IsSuccLimit omega1Ord := by
  unfold omega1Ord
  exact Cardinal.isSuccLimit_ord (le_of_lt Cardinal.aleph0_lt_aleph_one)

lemma add_one_lt_omega1Ord {α : Ordinal.{0}} (hα : α < omega1Ord) : α + 1 < omega1Ord := by
  simpa [Order.succ_eq_add_one] using isSuccLimit_omega1Ord.succ_lt hα

lemma ord_lt_add_one (α : Ordinal.{0}) : α < α + 1 := by
  simp

lemma ord_le_add_right (α β : Ordinal.{0}) : α ≤ α + β := by
  simp

lemma zeroOrd_ne_oneOrd : zeroOrd ≠ oneOrd := by
  intro h
  have hv : (0 : Ordinal.{0}) = 1 := congrArg Subtype.val h
  exact zero_ne_one hv

lemma decodeTree_treeCode (T : Set Seq) : decodeTree (treeCode T) = T := by
  ext s
  simp only [decodeTree, treeCode, Set.mem_ofPred_eq]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zeroOrd_ne_oneOrd h

lemma seq_eq_of_eq {s t : Seq} (hlen : s.len = t.len)
    (hval : ∀ (β : Ordinal.{0}) (hs : β < s.len.1) (ht : β < t.len.1),
      s.val ⟨β, hs⟩ = t.val ⟨β, ht⟩) : s = t := by
  cases s with
  | mk sl sv =>
    cases t with
    | mk tl tv =>
      dsimp only at hlen hval
      subst hlen
      congr
      funext i
      exact hval i.1 i.2 i.2

lemma nat_lt_isSuccLimit {β : Ordinal.{0}} (hβ : Order.IsSuccLimit β) :
    ∀ n : ℕ, (n : Ordinal.{0}) < β := by
  intro n
  induction n with
  | zero =>
    simpa using hβ.bot_lt
  | succ k ih =>
    have hsucc : (k : Ordinal.{0}) + 1 < β := by
      simpa [Order.succ_eq_add_one] using hβ.succ_lt ih
    simpa [Nat.cast_succ] using hsucc

lemma isPlayer2Round_nat (n : ℕ) : IsPlayer2Round (n : Ordinal.{0}) ↔ n % 2 = 1 := by
  constructor
  · rintro ⟨β, m, hβ0 | hβlim, heq⟩
    · rw [hβ0, zero_add] at heq
      have hnm : n = 2 * m + 1 := Nat.cast_injective heq
      omega
    · exfalso
      have hlt : (n : Ordinal.{0}) < β := nat_lt_isSuccLimit hβlim n
      have hle : β ≤ (n : Ordinal.{0}) := by
        rw [heq]
        exact ord_le_add_right β _
      exact not_lt_of_ge hle hlt
  · intro hodd
    refine ⟨0, n / 2, Or.inl rfl, ?_⟩
    rw [zero_add]
    have hEq : n = 2 * (n / 2) + 1 := by omega
    exact congrArg (Nat.cast : ℕ → Ordinal.{0}) hEq

lemma not_isPlayer2Round_omega0 : ¬ IsPlayer2Round Ordinal.omega0 := by
  rintro ⟨β, m, _, heq⟩
  have hcast : ((2 * m + 1 : ℕ) : Ordinal.{0}) = ((2 * m : ℕ) : Ordinal.{0}) + 1 := by
    push_cast
    rfl
  rw [hcast, ← add_assoc] at heq
  have hlt : β + ((2 * m : ℕ) : Ordinal.{0}) < Ordinal.omega0 := by
    rw [heq]
    exact ord_lt_add_one _
  have hsucc : β + ((2 * m : ℕ) : Ordinal.{0}) + 1 < Ordinal.omega0 := by
    simpa [Order.succ_eq_add_one] using Ordinal.isSuccLimit_omega0.succ_lt hlt
  rw [← heq] at hsucc
  exact lt_irrefl _ hsucc

lemma isPlayer2Round_omega0_add_one : IsPlayer2Round (Ordinal.omega0 + 1) := by
  refine ⟨Ordinal.omega0, 0, Or.inr Ordinal.isSuccLimit_omega0, ?_⟩
  simp

/-! ### Part 2: Non-determined binary game of length `ω` in ZFC -/

abbrev BinPlay := ℕ → Bool
abbrev BinStrat := List Bool → Bool

def listPrefix (p : BinPlay) (n : ℕ) : List Bool :=
  List.ofFn (fun i : Fin n => p i)

def FollowsI (σ : BinStrat) (p : BinPlay) : Prop :=
  ∀ n : ℕ, n % 2 = 0 → p n = σ (listPrefix p n)

def FollowsII (τ : BinStrat) (p : BinPlay) : Prop :=
  ∀ n : ℕ, n % 2 = 1 → p n = τ (listPrefix p n)

noncomputable def playAgainstI (σ : BinStrat) (q : ℕ → Bool) : BinPlay :=
  WellFounded.fix wellFounded_lt fun k f =>
    if k % 2 = 0 then
      σ (List.ofFn (fun i : Fin k => f i.1 i.2))
    else
      q (k / 2)

lemma playAgainstI_eq (σ : BinStrat) (q : ℕ → Bool) (k : ℕ) :
    playAgainstI σ q k =
      if k % 2 = 0 then σ (listPrefix (playAgainstI σ q) k) else q (k / 2) := by
  unfold playAgainstI listPrefix
  rw [WellFounded.fix_eq]

lemma followsI_playAgainstI (σ : BinStrat) (q : ℕ → Bool) :
    FollowsI σ (playAgainstI σ q) := by
  intro n hn
  rw [playAgainstI_eq, if_pos hn]

lemma injective_playAgainstI (σ : BinStrat) :
    Function.Injective (playAgainstI σ) := by
  intro q₁ q₂ h
  funext k
  have hk := congrFun h (2 * k + 1)
  rw [playAgainstI_eq, playAgainstI_eq] at hk
  have hodd : ¬ (2 * k + 1) % 2 = 0 := by omega
  rw [if_neg hodd, if_neg hodd] at hk
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simpa [hdiv] using hk

noncomputable def playAgainstII (τ : BinStrat) (q : ℕ → Bool) : BinPlay :=
  WellFounded.fix wellFounded_lt fun k f =>
    if k % 2 = 1 then
      τ (List.ofFn (fun i : Fin k => f i.1 i.2))
    else
      q (k / 2)

lemma playAgainstII_eq (τ : BinStrat) (q : ℕ → Bool) (k : ℕ) :
    playAgainstII τ q k =
      if k % 2 = 1 then τ (listPrefix (playAgainstII τ q) k) else q (k / 2) := by
  unfold playAgainstII listPrefix
  rw [WellFounded.fix_eq]

lemma followsII_playAgainstII (τ : BinStrat) (q : ℕ → Bool) :
    FollowsII τ (playAgainstII τ q) := by
  intro n hn
  rw [playAgainstII_eq, if_pos hn]

lemma injective_playAgainstII (τ : BinStrat) :
    Function.Injective (playAgainstII τ) := by
  intro q₁ q₂ h
  funext k
  have hk := congrFun h (2 * k)
  rw [playAgainstII_eq, playAgainstII_eq] at hk
  have heven : ¬ (2 * k) % 2 = 1 := by omega
  rw [if_neg heven, if_neg heven] at hk
  have hdiv : (2 * k) / 2 = k := by omega
  simpa [hdiv] using hk

lemma mk_binPlay : Cardinal.mk BinPlay = Cardinal.continuum := by
  rw [Cardinal.mk_pi]
  simp [Cardinal.two_power_aleph0]

lemma mk_binStrat : Cardinal.mk BinStrat = Cardinal.continuum := by
  have hlist : Cardinal.mk (List Bool) = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 (List Bool)
  rw [Cardinal.mk_arrow, hlist]
  simp [Cardinal.two_power_aleph0]

lemma exists_not_mem_of_lt_continuum {S : Set BinPlay} (hS : Cardinal.mk S < Cardinal.continuum)
    {g : (ℕ → Bool) → BinPlay} (hg : Function.Injective g) :
    ∃ q : ℕ → Bool, g q ∉ S := by
  by_contra hall
  push Not at hall
  let f : (ℕ → Bool) → S := fun q => ⟨g q, hall q⟩
  have hf : Function.Injective f := by
    intro q₁ q₂ h
    exact hg (congrArg Subtype.val h)
  have hle : Cardinal.mk (ℕ → Bool) ≤ Cardinal.mk S := Cardinal.mk_le_of_injective hf
  rw [mk_binPlay] at hle
  exact not_lt_of_ge hle hS

abbrev ContIdx : Type := Cardinal.continuum.ord.ToType

lemma mk_Iio_contIdx (i : ContIdx) :
    Cardinal.mk {j : ContIdx // j < i} < Cardinal.continuum := by
  have hlt : Ordinal.typein ((· < ·) : ContIdx → ContIdx → Prop) i < Cardinal.continuum.ord := by
    simpa [ContIdx] using Ordinal.typein_lt_type ((· < ·) : ContIdx → ContIdx → Prop) i
  have hcard : (Ordinal.typein ((· < ·) : ContIdx → ContIdx → Prop) i).card <
      Cardinal.continuum := Cardinal.lt_ord.mp hlt
  simpa [Ordinal.card_typein] using hcard

lemma exists_undetermined_binSet :
    ∃ A : Set BinPlay,
      (∀ τ : BinStrat, ∃ p : BinPlay, FollowsII τ p ∧ p ∈ A) ∧
      (∀ σ : BinStrat, ∃ p : BinPlay, FollowsI σ p ∧ p ∉ A) := by
  have hmk : Cardinal.mk ContIdx = Cardinal.mk BinStrat := by
    rw [mk_binStrat]
    simp [ContIdx, Cardinal.mk_toType]
  obtain ⟨e⟩ := Cardinal.eq.mp hmk
  have hstep :
      ∀ (i : ContIdx) (prev : ∀ j : ContIdx, j < i → BinPlay × BinPlay),
        ∃ ab : BinPlay × BinPlay,
          FollowsII (e i) ab.1 ∧
          (∀ j (hj : j < i), ab.1 ≠ (prev j hj).2) ∧
          FollowsI (e i) ab.2 ∧
          (∀ j (hj : j < i), ab.2 ≠ (prev j hj).1) ∧
          ab.2 ≠ ab.1 := by
    intro i prev
    let S₁ : Set BinPlay := Set.range (fun j : {j : ContIdx // j < i} => (prev j.1 j.2).2)
    have hS₁ : Cardinal.mk S₁ < Cardinal.continuum :=
      lt_of_le_of_lt Cardinal.mk_range_le (mk_Iio_contIdx i)
    obtain ⟨q₁, hq₁⟩ := exists_not_mem_of_lt_continuum hS₁ (injective_playAgainstII (e i))
    let aᵢ : BinPlay := playAgainstII (e i) q₁
    let S₂₀ : Set BinPlay := Set.range (fun j : {j : ContIdx // j < i} => (prev j.1 j.2).1)
    let S₂ : Set BinPlay := S₂₀ ∪ {aᵢ}
    have hS₂₀ : Cardinal.mk S₂₀ < Cardinal.continuum :=
      lt_of_le_of_lt Cardinal.mk_range_le (mk_Iio_contIdx i)
    have h1 : Cardinal.mk ({aᵢ} : Set BinPlay) < Cardinal.continuum := by
      rw [Cardinal.mk_singleton]
      exact lt_of_lt_of_le Cardinal.one_lt_aleph0 Cardinal.aleph0_le_continuum
    have hS₂ : Cardinal.mk S₂ < Cardinal.continuum :=
      lt_of_le_of_lt (Cardinal.mk_union_le S₂₀ {aᵢ})
        (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hS₂₀ h1)
    obtain ⟨q₂, hq₂⟩ := exists_not_mem_of_lt_continuum hS₂ (injective_playAgainstI (e i))
    let bᵢ : BinPlay := playAgainstI (e i) q₂
    refine ⟨(aᵢ, bᵢ), followsII_playAgainstII (e i) q₁, ?_, followsI_playAgainstI (e i) q₂, ?_, ?_⟩
    · intro j hj heq
      exact hq₁ ⟨⟨j, hj⟩, heq.symm⟩
    · intro j hj heq
      exact hq₂ (Or.inl ⟨⟨j, hj⟩, heq.symm⟩)
    · intro heq
      exact hq₂ (Or.inr heq)
  let F : ContIdx → BinPlay × BinPlay :=
    WellFounded.fix wellFounded_lt fun i prev => Classical.choose (hstep i prev)
  have hF : ∀ i : ContIdx,
      FollowsII (e i) (F i).1 ∧
      (∀ j < i, (F i).1 ≠ (F j).2) ∧
      FollowsI (e i) (F i).2 ∧
      (∀ j < i, (F i).2 ≠ (F j).1) ∧
      (F i).2 ≠ (F i).1 := by
    intro i
    have hspec := Classical.choose_spec (hstep i (fun j _ => F j))
    have hfix : F i = Classical.choose (hstep i (fun j _ => F j)) :=
      WellFounded.fix_eq _ _ i
    rw [← hfix] at hspec
    exact hspec
  have hdisj : ∀ i j : ContIdx, (F i).1 ≠ (F j).2 := by
    intro i j
    rcases lt_trichotomy j i with hji | rfl | hij
    · exact (hF i).2.1 j hji
    · exact (hF j).2.2.2.2.symm
    · exact ((hF j).2.2.2.1 i hij).symm
  refine ⟨Set.range (fun i => (F i).1), ?_, ?_⟩
  · intro τ
    refine ⟨(F (e.symm τ)).1, ?_, ⟨e.symm τ, rfl⟩⟩
    simpa using (hF (e.symm τ)).1
  · intro σ
    refine ⟨(F (e.symm σ)).2, ?_, ?_⟩
    · simpa using (hF (e.symm σ)).2.2.1
    · rintro ⟨j, hj⟩
      exact hdisj j (e.symm σ) hj

/-! ### Part 3: Embedding `A` into a height-`ω + 2` clopen game `T₀ A ∈ D_{ω₁}^{1?}` -/

noncomputable def boolToOrd (b : Bool) : CountableOrd :=
  if b then oneOrd else zeroOrd

lemma boolToOrd_eq_zero_or_one (b : Bool) :
    boolToOrd b = zeroOrd ∨ boolToOrd b = oneOrd := by
  cases b <;> simp [boolToOrd]

lemma boolToOrd_injective : Function.Injective boolToOrd := by
  intro b₁ b₂ h
  cases b₁ <;> cases b₂ <;> simp [boolToOrd] at h ⊢
  · exact absurd h zeroOrd_ne_oneOrd
  · exact absurd h.symm zeroOrd_ne_oneOrd

noncomputable def natOrd (n : ℕ) : CountableOrd :=
  ⟨(n : Ordinal.{0}), lt_trans (Ordinal.natCast_lt_omega0 n) omega0_lt_omega1Ord⟩

noncomputable def omega0Ord : CountableOrd :=
  ⟨Ordinal.omega0, omega0_lt_omega1Ord⟩

noncomputable def omega0Add1Ord : CountableOrd :=
  ⟨Ordinal.omega0 + 1, add_one_lt_omega1Ord omega0_lt_omega1Ord⟩

noncomputable def omega0Add2Ord : CountableOrd :=
  ⟨Ordinal.omega0 + 1 + 1, add_one_lt_omega1Ord (add_one_lt_omega1Ord omega0_lt_omega1Ord)⟩

noncomputable def toNatOfLtOmega0 {β : Ordinal.{0}} (h : β < Ordinal.omega0) : ℕ :=
  Classical.choose (Ordinal.lt_omega0.mp h)

lemma natCast_toNatOfLtOmega0 {β : Ordinal.{0}} (h : β < Ordinal.omega0) :
    ((toNatOfLtOmega0 h : ℕ) : Ordinal.{0}) = β :=
  (Classical.choose_spec (Ordinal.lt_omega0.mp h)).symm

lemma toNatOfLtOmega0_natCast (n : ℕ) :
    toNatOfLtOmega0 (Ordinal.natCast_lt_omega0 n) = n :=
  Nat.cast_injective (natCast_toNatOfLtOmega0 (Ordinal.natCast_lt_omega0 n))

noncomputable def ofList (l : List Bool) : Seq :=
  ⟨natOrd l.length, fun i =>
    let hi : i.1 < Ordinal.omega0 := lt_trans i.2 (Ordinal.natCast_lt_omega0 l.length)
    boolToOrd (l.get ⟨toNatOfLtOmega0 hi,
      Nat.cast_lt.mp ((natCast_toNatOfLtOmega0 hi).symm ▸ i.2)⟩)⟩

lemma playPrefix_natOrd_eq_ofList {p : CountableOrd → CountableOrd} {q : BinPlay} {n : ℕ}
    (h : ∀ m < n, p (natOrd m) = boolToOrd (q m)) :
    playPrefix p (natOrd n) = ofList (listPrefix q n) := by
  apply seq_eq_of_eq
  · apply Subtype.ext
    simp [playPrefix, ofList, listPrefix, natOrd]
  · intro β hs ht
    have hβ : β < Ordinal.omega0 := lt_trans hs (Ordinal.natCast_lt_omega0 n)
    set k := toNatOfLtOmega0 hβ
    have hk_eq : (k : Ordinal.{0}) = β := natCast_toNatOfLtOmega0 hβ
    have hk_lt : k < n := by
      have : (k : Ordinal.{0}) < (n : Ordinal.{0}) := by rw [hk_eq]; exact hs
      exact Nat.cast_lt.mp this
    have h1 : (playPrefix p (natOrd n)).val ⟨β, hs⟩ = p (natOrd k) := by
      dsimp only [playPrefix]
      congr 1
      apply Subtype.ext
      exact hk_eq.symm
    have h2 : (ofList (listPrefix q n)).val ⟨β, ht⟩ = boolToOrd (q k) := by
      dsimp only [ofList, listPrefix]
      simp [k]
    rw [h1, h2, h k hk_lt]

/-- Height-`ω + 2` subtree of `ω₁^{<ω₁}` encoding the length-`ω` binary game `A`. -/
def T0 (A : Set BinPlay) : Set Seq :=
  {s | (s.len.1 ≤ Ordinal.omega0 ∧ ∀ i, s.val i = zeroOrd ∨ s.val i = oneOrd) ∨
       (s.len.1 = Ordinal.omega0 + 1 ∧
         (∀ i, s.val i = zeroOrd ∨ s.val i = oneOrd) ∧
         (∃ q ∈ A, ∀ (n : ℕ) (hn : (n : Ordinal.{0}) < s.len.1),
           s.val ⟨(n : Ordinal.{0}), hn⟩ = boolToOrd (q n)) ∧
         (∀ hω : Ordinal.omega0 < s.len.1, s.val ⟨Ordinal.omega0, hω⟩ = zeroOrd))}

lemma T0_isSubtree (A : Set BinPlay) : IsSubtree (T0 A) := by
  intro s t ht hpre
  rcases hpre with ⟨hlen, hval⟩
  rcases ht with ⟨htlen, htbin⟩ | ⟨htlen, htbin, htA, htω⟩
  · left
    refine ⟨le_trans hlen htlen, fun i => ?_⟩
    rw [hval i.1 i.2 (lt_of_lt_of_le i.2 hlen)]
    exact htbin _
  · rcases lt_or_eq_of_le hlen with hlt | heq
    · left
      have hsle : s.len.1 ≤ Ordinal.omega0 := by
        rw [htlen] at hlt
        exact Order.lt_succ_iff.mp (by simpa [Order.succ_eq_add_one] using hlt)
      refine ⟨hsle, fun i => ?_⟩
      rw [hval i.1 i.2 (lt_of_lt_of_le i.2 hlen)]
      exact htbin _
    · right
      have hst : s = t := seq_eq_of_eq (Subtype.ext heq) hval
      rw [hst]
      exact ⟨htlen, htbin, htA, htω⟩

lemma T0_not_hasBranch (A : Set BinPlay) : ¬ HasBranch (T0 A) := by
  rintro ⟨p, hp⟩
  have h2 := hp omega0Add2Ord
  dsimp only [T0, playPrefix, omega0Add2Ord, Set.mem_ofPred_eq] at h2
  rcases h2 with ⟨hle, _⟩ | ⟨heq, _⟩
  · have hlt : Ordinal.omega0 < Ordinal.omega0 + 1 + 1 :=
      lt_trans (ord_lt_add_one _) (ord_lt_add_one _)
    exact not_lt_of_ge hle hlt
  · have hlt : Ordinal.omega0 + 1 < Ordinal.omega0 + 1 + 1 :=
      ord_lt_add_one _
    exact ne_of_gt hlt heq

/-- Build a full play on `ω₁` where player `2` follows `σ` and player `1` plays `q` at finite
even rounds and `0` at rounds `≥ ω`. -/
noncomputable def buildPlayP2 (σ : X) (q : BinPlay) : CountableOrd → CountableOrd :=
  WellFounded.fix (InvImage.wf Subtype.val wellFounded_lt) fun α prev =>
    open scoped Classical in
    if IsPlayer2Round α.1 then
      σ ⟨α, fun i => prev ⟨i.1, lt_trans i.2 α.2⟩ i.2⟩
    else if h : α.1 < Ordinal.omega0 then
      boolToOrd (q (toNatOfLtOmega0 h))
    else
      zeroOrd

lemma buildPlayP2_eq (σ : X) (q : BinPlay) (α : CountableOrd) :
    buildPlayP2 σ q α =
      open scoped Classical in
      if IsPlayer2Round α.1 then
        σ (playPrefix (buildPlayP2 σ q) α)
      else if h : α.1 < Ordinal.omega0 then
        boolToOrd (q (toNatOfLtOmega0 h))
      else
        zeroOrd := by
  unfold buildPlayP2
  rw [WellFounded.fix_eq]
  rfl

lemma followsP2_buildPlayP2 (σ : X) (q : BinPlay) : FollowsP2 σ (buildPlayP2 σ q) := by
  intro α hα
  rw [buildPlayP2_eq, if_pos hα]

lemma buildPlayP2_nat_even (σ : X) (q : BinPlay) {n : ℕ} (hn : n % 2 = 0) :
    buildPlayP2 σ q (natOrd n) = boolToOrd (q n) := by
  rw [buildPlayP2_eq]
  have hnot2 : ¬ IsPlayer2Round (natOrd n).1 := by
    rw [natOrd, isPlayer2Round_nat]
    omega
  have hlt : (natOrd n).1 < Ordinal.omega0 := Ordinal.natCast_lt_omega0 n
  rw [if_neg hnot2, dif_pos hlt]
  exact congrArg (fun k => boolToOrd (q k)) (toNatOfLtOmega0_natCast n)

lemma buildPlayP2_omega0 (σ : X) (q : BinPlay) :
    buildPlayP2 σ q omega0Ord = zeroOrd := by
  rw [buildPlayP2_eq]
  have hnot2 : ¬ IsPlayer2Round omega0Ord.1 := not_isPlayer2Round_omega0
  have hnotlt : ¬ omega0Ord.1 < Ordinal.omega0 := lt_irrefl _
  rw [if_neg hnot2, dif_neg hnotlt]

/-- Build a full play on `ω₁` where player `1` follows `σ` and player `2` plays `q` at finite
odd rounds and `0` at rounds `≥ ω`. -/
noncomputable def buildPlayP1 (σ : X) (q : BinPlay) : CountableOrd → CountableOrd :=
  WellFounded.fix (InvImage.wf Subtype.val wellFounded_lt) fun α prev =>
    open scoped Classical in
    if IsPlayer1Round α.1 then
      σ ⟨α, fun i => prev ⟨i.1, lt_trans i.2 α.2⟩ i.2⟩
    else if h : α.1 < Ordinal.omega0 then
      boolToOrd (q (toNatOfLtOmega0 h))
    else
      zeroOrd

lemma buildPlayP1_eq (σ : X) (q : BinPlay) (α : CountableOrd) :
    buildPlayP1 σ q α =
      open scoped Classical in
      if IsPlayer1Round α.1 then
        σ (playPrefix (buildPlayP1 σ q) α)
      else if h : α.1 < Ordinal.omega0 then
        boolToOrd (q (toNatOfLtOmega0 h))
      else
        zeroOrd := by
  unfold buildPlayP1
  rw [WellFounded.fix_eq]
  rfl

lemma followsP1_buildPlayP1 (σ : X) (q : BinPlay) : FollowsP1 σ (buildPlayP1 σ q) := by
  intro α hα
  rw [buildPlayP1_eq, if_pos hα]

lemma buildPlayP1_nat_odd (σ : X) (q : BinPlay) {n : ℕ} (hn : n % 2 = 1) :
    buildPlayP1 σ q (natOrd n) = boolToOrd (q n) := by
  rw [buildPlayP1_eq]
  have hnot1 : ¬ IsPlayer1Round (natOrd n).1 := by
    unfold IsPlayer1Round
    push Not
    exact (isPlayer2Round_nat n).mpr hn
  have hlt : (natOrd n).1 < Ordinal.omega0 := Ordinal.natCast_lt_omega0 n
  rw [if_neg hnot1, dif_pos hlt]
  exact congrArg (fun k => boolToOrd (q k)) (toNatOfLtOmega0_natCast n)

lemma T0_no_winningP2 {A : Set BinPlay}
    (hA : ∀ τ : BinStrat, ∃ p : BinPlay, FollowsII τ p ∧ p ∈ A) :
    ¬ ∃ σ : X, IsWinningP2 (T0 A) σ := by
  rintro ⟨σ, hσ⟩
  open scoped Classical in
  let τ : BinStrat := fun l => decide (σ (ofList l) = oneOrd)
  obtain ⟨q, hq_fol, hq_in⟩ := hA τ
  let p := buildPlayP2 σ q
  have hp_fol : FollowsP2 σ p := followsP2_buildPlayP2 σ q
  suffices hwin : P1Wins (T0 A) p from hσ p hp_fol hwin
  by_cases hbad : ∃ n : ℕ, p (natOrd n) ≠ zeroOrd ∧ p (natOrd n) ≠ oneOrd
  · let n₀ := Nat.find hbad
    have hn₀_bad : p (natOrd n₀) ≠ zeroOrd ∧ p (natOrd n₀) ≠ oneOrd := Nat.find_spec hbad
    have hn₀_min : ∀ m < n₀, p (natOrd m) = zeroOrd ∨ p (natOrd m) = oneOrd := by
      intro m hm
      have hnot := Nat.find_min hbad hm
      tauto
    have hn₀_odd : n₀ % 2 = 1 := by
      by_contra hne
      have hev : n₀ % 2 = 0 := by omega
      have hp_eq := buildPlayP2_nat_even σ q hev
      rcases boolToOrd_eq_zero_or_one (q n₀) with h0 | h1
      · exact hn₀_bad.1 (hp_eq.trans h0)
      · exact hn₀_bad.2 (hp_eq.trans h1)
    refine ⟨natOrd n₀, add_one_lt_omega1Ord (natOrd n₀).2,
      (isPlayer2Round_nat n₀).mpr hn₀_odd, ?_, ?_⟩
    · left
      refine ⟨le_of_lt (Ordinal.natCast_lt_omega0 n₀), ?_⟩
      intro i
      have hi : i.1 < Ordinal.omega0 := lt_trans i.2 (Ordinal.natCast_lt_omega0 n₀)
      set m := toNatOfLtOmega0 hi
      have hm_eq : (m : Ordinal.{0}) = i.1 := natCast_toNatOfLtOmega0 hi
      have hm_lt : m < n₀ := by
        have : (m : Ordinal.{0}) < (n₀ : Ordinal.{0}) := by rw [hm_eq]; exact i.2
        exact Nat.cast_lt.mp this
      have hval : (playPrefix p (natOrd n₀)).val i = p (natOrd m) := by
        dsimp only [playPrefix]
        congr 1
        apply Subtype.ext
        exact hm_eq.symm
      rw [hval]
      exact hn₀_min m hm_lt
    · intro hmem
      have hbin : ∀ i, (playPrefix p ⟨(n₀ : Ordinal.{0}) + 1,
          add_one_lt_omega1Ord (natOrd n₀).2⟩).val i = zeroOrd ∨
        (playPrefix p ⟨(n₀ : Ordinal.{0}) + 1,
          add_one_lt_omega1Ord (natOrd n₀).2⟩).val i = oneOrd := by
        rcases hmem with ⟨_, hb⟩ | ⟨_, hb, _⟩ <;> exact hb
      have hlt : (n₀ : Ordinal.{0}) < (n₀ : Ordinal.{0}) + 1 :=
        ord_lt_add_one _
      have hi := hbin ⟨(n₀ : Ordinal.{0}), hlt⟩
      have hval : (playPrefix p ⟨(n₀ : Ordinal.{0}) + 1,
          add_one_lt_omega1Ord (natOrd n₀).2⟩).val ⟨(n₀ : Ordinal.{0}), hlt⟩ = p (natOrd n₀) := rfl
      rw [hval] at hi
      rcases hi with h0 | h1
      · exact hn₀_bad.1 h0
      · exact hn₀_bad.2 h1
  · push Not at hbad
    have hbin_all : ∀ n : ℕ, p (natOrd n) = zeroOrd ∨ p (natOrd n) = oneOrd := by
      intro n
      by_cases h0 : p (natOrd n) = zeroOrd
      · exact Or.inl h0
      · exact Or.inr (hbad n h0)
    have hmatch : ∀ n : ℕ, p (natOrd n) = boolToOrd (q n) := by
      intro n
      induction n using Nat.strongRecOn with
      | ind k ih =>
        by_cases hodd : k % 2 = 1
        · have hk2 : IsPlayer2Round (natOrd k).1 := (isPlayer2Round_nat k).mpr hodd
          have hp_k : p (natOrd k) = σ (playPrefix p (natOrd k)) := hp_fol (natOrd k) hk2
          have hpre : playPrefix p (natOrd k) = ofList (listPrefix q k) :=
            playPrefix_natOrd_eq_ofList ih
          rw [hpre] at hp_k
          have hqk : q k = τ (listPrefix q k) := hq_fol k hodd
          rw [hqk]
          dsimp only [τ, boolToOrd]
          rcases hbin_all k with h0 | h1
          · rw [hp_k] at h0
            simp [hp_k, h0, zeroOrd_ne_oneOrd]
          · rw [hp_k] at h1
            simp [hp_k, h1]
        · have hev : k % 2 = 0 := by omega
          exact buildPlayP2_nat_even σ q hev
    refine ⟨omega0Add1Ord, add_one_lt_omega1Ord omega0Add1Ord.2,
      isPlayer2Round_omega0_add_one, ?_, ?_⟩
    · right
      refine ⟨rfl, ?_, ⟨q, hq_in, ?_⟩, ?_⟩
      · intro i
        have hi : i.1 ≤ Ordinal.omega0 := by
          have hi' : i.1 < Ordinal.omega0 + 1 := i.2
          exact Order.lt_succ_iff.mp (by simpa [Order.succ_eq_add_one] using hi')
        rcases lt_or_eq_of_le hi with hlt | heq
        · set n := toNatOfLtOmega0 hlt
          have hn_eq : (n : Ordinal.{0}) = i.1 := natCast_toNatOfLtOmega0 hlt
          have hval : (playPrefix p omega0Add1Ord).val i = p (natOrd n) := by
            dsimp only [playPrefix]
            congr 1
            apply Subtype.ext
            exact hn_eq.symm
          rw [hval]
          exact hbin_all n
        · have hval : (playPrefix p omega0Add1Ord).val i = p omega0Ord := by
            dsimp only [playPrefix]
            congr 1
            apply Subtype.ext
            exact heq
          rw [hval]
          exact Or.inl (buildPlayP2_omega0 σ q)
      · intro n hn
        exact hmatch n
      · intro hω
        exact buildPlayP2_omega0 σ q
    · intro hmem
      dsimp only [T0, playPrefix, omega0Add1Ord, Set.mem_ofPred_eq] at hmem
      rcases hmem with ⟨hle, _⟩ | ⟨heq, _⟩
      · have hlt : Ordinal.omega0 < Ordinal.omega0 + 1 + 1 :=
          lt_trans (ord_lt_add_one _) (ord_lt_add_one _)
        exact not_lt_of_ge hle hlt
      · have hlt : Ordinal.omega0 + 1 < Ordinal.omega0 + 1 + 1 :=
          ord_lt_add_one _
        exact ne_of_gt hlt heq

lemma T0_no_winningP1 {A : Set BinPlay}
    (hA : ∀ σ : BinStrat, ∃ p : BinPlay, FollowsI σ p ∧ p ∉ A) :
    ¬ ∃ σ : X, IsWinningP1 (T0 A) σ := by
  rintro ⟨σ, hσ⟩
  open scoped Classical in
  let σ₀ : BinStrat := fun l => decide (σ (ofList l) = oneOrd)
  obtain ⟨q, hq_fol, hq_out⟩ := hA σ₀
  let p := buildPlayP1 σ q
  have hp_fol : FollowsP1 σ p := followsP1_buildPlayP1 σ q
  have hwin : P1Wins (T0 A) p := hσ p hp_fol
  rcases hwin with ⟨α, hα1, hα2, hα_in, hα1_out⟩
  by_cases hbad : ∃ n : ℕ, p (natOrd n) ≠ zeroOrd ∧ p (natOrd n) ≠ oneOrd
  · let n₀ := Nat.find hbad
    have hn₀_bad : p (natOrd n₀) ≠ zeroOrd ∧ p (natOrd n₀) ≠ oneOrd := Nat.find_spec hbad
    have hn₀_min : ∀ m < n₀, p (natOrd m) = zeroOrd ∨ p (natOrd m) = oneOrd := by
      intro m hm
      have hnot := Nat.find_min hbad hm
      tauto
    have hn₀_even : n₀ % 2 = 0 := by
      by_contra hne
      have hodd : n₀ % 2 = 1 := by omega
      have hp_eq := buildPlayP1_nat_odd σ q hodd
      rcases boolToOrd_eq_zero_or_one (q n₀) with h0 | h1
      · exact hn₀_bad.1 (hp_eq.trans h0)
      · exact hn₀_bad.2 (hp_eq.trans h1)
    rcases lt_trichotomy α.1 (n₀ : Ordinal.{0}) with hlt | heq | hgt
    · apply hα1_out
      left
      have hle : α.1 + 1 ≤ (n₀ : Ordinal.{0}) :=
        by simpa [Order.succ_eq_add_one] using Order.succ_le_iff.mpr hlt
      refine ⟨le_trans hle (le_of_lt (Ordinal.natCast_lt_omega0 n₀)), ?_⟩
      intro i
      have hi_lt : i.1 < (n₀ : Ordinal.{0}) := lt_of_lt_of_le i.2 hle
      have hi_ω : i.1 < Ordinal.omega0 := lt_trans hi_lt (Ordinal.natCast_lt_omega0 n₀)
      set m := toNatOfLtOmega0 hi_ω
      have hm_eq : (m : Ordinal.{0}) = i.1 := natCast_toNatOfLtOmega0 hi_ω
      have hm_lt : m < n₀ := by
        have : (m : Ordinal.{0}) < (n₀ : Ordinal.{0}) := by rw [hm_eq]; exact hi_lt
        exact Nat.cast_lt.mp this
      have hval : (playPrefix p ⟨α.1 + 1, hα1⟩).val i = p (natOrd m) := by
        dsimp only [playPrefix]
        congr 1
        apply Subtype.ext
        exact hm_eq.symm
      rw [hval]
      exact hn₀_min m hm_lt
    · rw [heq, isPlayer2Round_nat] at hα2
      omega
    · have hbin : ∀ i, (playPrefix p α).val i = zeroOrd ∨ (playPrefix p α).val i = oneOrd := by
        rcases hα_in with ⟨_, hb⟩ | ⟨_, hb, _⟩ <;> exact hb
      have hi := hbin ⟨(n₀ : Ordinal.{0}), hgt⟩
      have hval : (playPrefix p α).val ⟨(n₀ : Ordinal.{0}), hgt⟩ = p (natOrd n₀) := rfl
      rw [hval] at hi
      rcases hi with h0 | h1
      · exact hn₀_bad.1 h0
      · exact hn₀_bad.2 h1
  · push Not at hbad
    have hbin_all : ∀ n : ℕ, p (natOrd n) = zeroOrd ∨ p (natOrd n) = oneOrd := by
      intro n
      by_cases h0 : p (natOrd n) = zeroOrd
      · exact Or.inl h0
      · exact Or.inr (hbad n h0)
    have hmatch : ∀ n : ℕ, p (natOrd n) = boolToOrd (q n) := by
      intro n
      induction n using Nat.strongRecOn with
      | ind k ih =>
        by_cases hev : k % 2 = 0
        · have hk1 : IsPlayer1Round (natOrd k).1 := by
            unfold IsPlayer1Round
            rw [natOrd, isPlayer2Round_nat]
            omega
          have hp_k : p (natOrd k) = σ (playPrefix p (natOrd k)) := hp_fol (natOrd k) hk1
          have hpre : playPrefix p (natOrd k) = ofList (listPrefix q k) :=
            playPrefix_natOrd_eq_ofList ih
          rw [hpre] at hp_k
          have hqk : q k = σ₀ (listPrefix q k) := hq_fol k hev
          rw [hqk]
          dsimp only [σ₀, boolToOrd]
          rcases hbin_all k with h0 | h1
          · rw [hp_k] at h0
            simp [hp_k, h0, zeroOrd_ne_oneOrd]
          · rw [hp_k] at h1
            simp [hp_k, h1]
        · have hodd : k % 2 = 1 := by omega
          exact buildPlayP1_nat_odd σ q hodd
    rcases lt_trichotomy α.1 Ordinal.omega0 with hlt | heq | hgt
    · apply hα1_out
      left
      have hle : α.1 + 1 ≤ Ordinal.omega0 :=
        le_of_lt (by simpa [Order.succ_eq_add_one] using Ordinal.isSuccLimit_omega0.succ_lt hlt)
      refine ⟨hle, ?_⟩
      intro i
      have hi_ω : i.1 < Ordinal.omega0 := lt_of_lt_of_le i.2 hle
      set m := toNatOfLtOmega0 hi_ω
      have hm_eq : (m : Ordinal.{0}) = i.1 := natCast_toNatOfLtOmega0 hi_ω
      have hval : (playPrefix p ⟨α.1 + 1, hα1⟩).val i = p (natOrd m) := by
        dsimp only [playPrefix]
        congr 1
        apply Subtype.ext
        exact hm_eq.symm
      rw [hval]
      exact hbin_all m
    · rw [heq] at hα2
      exact not_isPlayer2Round_omega0 hα2
    · rcases hα_in with ⟨hle, _⟩ | ⟨heq1, _, ⟨q', hq'_in, hq'_eq⟩, _⟩
      · exact not_lt_of_ge hle hgt
      · have hqq' : q' = q := by
          funext n
          have hn : (n : Ordinal.{0}) < α.1 := lt_trans (Ordinal.natCast_lt_omega0 n) hgt
          have h1 := hq'_eq n hn
          have h2 : (playPrefix p α).val ⟨(n : Ordinal.{0}), hn⟩ = p (natOrd n) := rfl
          rw [h2, hmatch n] at h1
          exact boolToOrd_injective h1.symm
        rw [hqq'] at hq'_in
        exact hq_out hq'_in

/-! ### Part 4: Proof of `PlusStatement` -/

theorem plusStatement_proof : PlusStatement := by
  obtain ⟨A, hA_II, hA_I⟩ := exists_undetermined_binSet
  have hT0_in_D1 : T0 A ∈ D1Question :=
    ⟨⟨T0_isSubtree A, T0_no_winningP2 hA_II⟩, ⟨T0_isSubtree A, T0_not_hasBranch A⟩⟩
  have hT0_no_P1 : ¬ ∃ σ : X, IsWinningP1 (T0 A) σ := T0_no_winningP1 hA_I
  let c : D1Code := ⟨treeCode (T0 A), ⟨T0 A, hT0_in_D1, rfl⟩⟩
  let F : C1Code → D1Code := fun _ => c
  let domG : Set X := Set.univ
  let G : domG → X := fun x => x.1
  refine ⟨F, domG, G, ?_, ?_, ?_⟩
  · exact @continuous_const C1Code D1Code
      (@instTopologicalSpaceSubtype X C1Code tau)
      (@instTopologicalSpaceSubtype X D1Code tau) c
  · exact @continuous_subtype_val X tau domG
  · intro T hT σ hwin
    dsimp only [F, c] at hwin
    rw [decodeTree_treeCode] at hwin
    exact absurd ⟨σ, hwin⟩ hT0_no_P1

end OMA.P_mo_447767

theorem OMA.solution : type_of% @OMA.S_mo_447767.main :=
  OMA.P_mo_447767.plusStatement_proof
