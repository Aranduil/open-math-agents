import OMAReductions.R_oeis_a248007_R1_H1_R1

-- Step oeis-a248007.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a248007.R1.H1.R1
-- Credit: @perturbedmuffin
-- For every n in (290, 590] an explicit m > 0 with (m + n) | phi m * phi n is exhibited, so the
-- squarefree and totient hypotheses are not needed. The range is cut into blocks of 30 so that
-- each declaration is elaborated on its own.

namespace OMAWitness248007

set_option maxRecDepth 20000 in
private lemma block0 : ∀ n : ℕ, 290 < n → n ≤ 320 →
    ∃ m : ℕ, 0 < m ∧ m + n ∣ m.totient * n.totient := by
  intro n h1 h2
  interval_cases n
  · exact ⟨93, by norm_num, by decide⟩
  · exact ⟨86, by norm_num, by decide⟩
  · exact ⟨291, by norm_num, by decide⟩
  · exact ⟨42, by norm_num, by decide⟩
  · exact ⟨169, by norm_num, by decide⟩
  · exact ⟨88, by norm_num, by decide⟩
  · exact ⟨27, by norm_num, by decide⟩
  · exact ⟨146, by norm_num, by decide⟩
  · exact ⟨31, by norm_num, by decide⟩
  · exact ⟨20, by norm_num, by decide⟩
  · exact ⟨35, by norm_num, by decide⟩
  · exact ⟨138, by norm_num, by decide⟩
  · exact ⟨17, by norm_num, by decide⟩
  · exact ⟨80, by norm_num, by decide⟩
  · exact ⟨15, by norm_num, by decide⟩
  · exact ⟨46, by norm_num, by decide⟩
  · exact ⟨33, by norm_num, by decide⟩
  · exact ⟨52, by norm_num, by decide⟩
  · exact ⟨31, by norm_num, by decide⟩
  · exact ⟨106, by norm_num, by decide⟩
  · exact ⟨61, by norm_num, by decide⟩
  · exact ⟨72, by norm_num, by decide⟩
  · exact ⟨38, by norm_num, by decide⟩
  · exact ⟨37, by norm_num, by decide⟩
  · exact ⟨117, by norm_num, by decide⟩
  · exact ⟨68, by norm_num, by decide⟩
  · exact ⟨107, by norm_num, by decide⟩
  · exact ⟨59, by norm_num, by decide⟩
  · exact ⟨31, by norm_num, by decide⟩
  · exact ⟨192, by norm_num, by decide⟩

set_option maxRecDepth 20000 in
private lemma block1 : ∀ n : ℕ, 320 < n → n ≤ 350 →
    ∃ m : ℕ, 0 < m ∧ m + n ∣ m.totient * n.totient := by
  intro n h1 h2
  interval_cases n
  · exact ⟨103, by norm_num, by decide⟩
  · exact ⟨30, by norm_num, by decide⟩
  · exact ⟨61, by norm_num, by decide⟩
  · exact ⟨108, by norm_num, by decide⟩
  · exact ⟨35, by norm_num, by decide⟩
  · exact ⟨166, by norm_num, by decide⟩
  · exact ⟨33, by norm_num, by decide⟩
  · exact ⟨56, by norm_num, by decide⟩
  · exact ⟨31, by norm_num, by decide⟩
  · exact ⟨310, by norm_num, by decide⟩
  · exact ⟨65, by norm_num, by decide⟩
  · exact ⟨37, by norm_num, by decide⟩
  · exact ⟨51, by norm_num, by decide⟩
  · exact ⟨330, by norm_num, by decide⟩
  · exact ⟨17, by norm_num, by decide⟩
  · exact ⟨48, by norm_num, by decide⟩
  · exact ⟨79, by norm_num, by decide⟩
  · exact ⟨78, by norm_num, by decide⟩
  · exact ⟨45, by norm_num, by decide⟩
  · exact ⟨172, by norm_num, by decide⟩
  · exact ⟨19, by norm_num, by decide⟩
  · exact ⟨90, by norm_num, by decide⟩
  · exact ⟨77, by norm_num, by decide⟩
  · exact ⟨40, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨342, by norm_num, by decide⟩
  · exact ⟨172, by norm_num, by decide⟩
  · exact ⟨100, by norm_num, by decide⟩
  · exact ⟨71, by norm_num, by decide⟩
  · exact ⟨34, by norm_num, by decide⟩

set_option maxRecDepth 20000 in
private lemma block2 : ∀ n : ℕ, 350 < n → n ≤ 380 →
    ∃ m : ℕ, 0 < m ∧ m + n ∣ m.totient * n.totient := by
  intro n h1 h2
  interval_cases n
  · exact ⟨81, by norm_num, by decide⟩
  · exact ⟨160, by norm_num, by decide⟩
  · exact ⟨175, by norm_num, by decide⟩
  · exact ⟨110, by norm_num, by decide⟩
  · exact ⟨65, by norm_num, by decide⟩
  · exact ⟨124, by norm_num, by decide⟩
  · exact ⟨27, by norm_num, by decide⟩
  · exact ⟨354, by norm_num, by decide⟩
  · exact ⟨357, by norm_num, by decide⟩
  · exact ⟨24, by norm_num, by decide⟩
  · exact ⟨95, by norm_num, by decide⟩
  · exact ⟨58, by norm_num, by decide⟩
  · exact ⟨77, by norm_num, by decide⟩
  · exact ⟨20, by norm_num, by decide⟩
  · exact ⟨67, by norm_num, by decide⟩
  · exact ⟨94, by norm_num, by decide⟩
  · exact ⟨182, by norm_num, by decide⟩
  · exact ⟨83, by norm_num, by decide⟩
  · exact ⟨15, by norm_num, by decide⟩
  · exact ⟨62, by norm_num, by decide⟩
  · exact ⟨45, by norm_num, by decide⟩
  · exact ⟨108, by norm_num, by decide⟩
  · exact ⟨123, by norm_num, by decide⟩
  · exact ⟨251, by norm_num, by decide⟩
  · exact ⟨25, by norm_num, by decide⟩
  · exact ⟨38, by norm_num, by decide⟩
  · exact ⟨127, by norm_num, by decide⟩
  · exact ⟨108, by norm_num, by decide⟩
  · exact ⟨41, by norm_num, by decide⟩
  · exact ⟨52, by norm_num, by decide⟩

set_option maxRecDepth 20000 in
private lemma block3 : ∀ n : ℕ, 380 < n → n ≤ 410 →
    ∃ m : ℕ, 0 < m ∧ m + n ∣ m.totient * n.totient := by
  intro n h1 h2
  interval_cases n
  · exact ⟨123, by norm_num, by decide⟩
  · exact ⟨74, by norm_num, by decide⟩
  · exact ⟨190, by norm_num, by decide⟩
  · exact ⟨128, by norm_num, by decide⟩
  · exact ⟨95, by norm_num, by decide⟩
  · exact ⟨190, by norm_num, by decide⟩
  · exact ⟨33, by norm_num, by decide⟩
  · exact ⟨284, by norm_num, by decide⟩
  · exact ⟨131, by norm_num, by decide⟩
  · exact ⟨58, by norm_num, by decide⟩
  · exact ⟨185, by norm_num, by decide⟩
  · exact ⟨49, by norm_num, by decide⟩
  · exact ⟨127, by norm_num, by decide⟩
  · exact ⟨194, by norm_num, by decide⟩
  · exact ⟨21, by norm_num, by decide⟩
  · exact ⟨84, by norm_num, by decide⟩
  · exact ⟨35, by norm_num, by decide⟩
  · exact ⟨130, by norm_num, by decide⟩
  · exact ⟨33, by norm_num, by decide⟩
  · exact ⟨112, by norm_num, by decide⟩
  · exact ⟨79, by norm_num, by decide⟩
  · exact ⟨93, by norm_num, by decide⟩
  · exact ⟨77, by norm_num, by decide⟩
  · exact ⟨76, by norm_num, by decide⟩
  · exact ⟨27, by norm_num, by decide⟩
  · exact ⟨98, by norm_num, by decide⟩
  · exact ⟨73, by norm_num, by decide⟩
  · exact ⟨104, by norm_num, by decide⟩
  · exact ⟨83, by norm_num, by decide⟩
  · exact ⟨70, by norm_num, by decide⟩

set_option maxRecDepth 20000 in
private lemma block4 : ∀ n : ℕ, 410 < n → n ≤ 440 →
    ∃ m : ℕ, 0 < m ∧ m + n ∣ m.totient * n.totient := by
  intro n h1 h2
  interval_cases n
  · exact ⟨99, by norm_num, by decide⟩
  · exact ⟨132, by norm_num, by decide⟩
  · exact ⟨22, by norm_num, by decide⟩
  · exact ⟨114, by norm_num, by decide⟩
  · exact ⟨77, by norm_num, by decide⟩
  · exact ⟨96, by norm_num, by decide⟩
  · exact ⟨89, by norm_num, by decide⟩
  · exact ⟨86, by norm_num, by decide⟩
  · exact ⟨37, by norm_num, by decide⟩
  · exact ⟨156, by norm_num, by decide⟩
  · exact ⟨209, by norm_num, by decide⟩
  · exact ⟨208, by norm_num, by decide⟩
  · exact ⟨129, by norm_num, by decide⟩
  · exact ⟨152, by norm_num, by decide⟩
  · exact ⟨87, by norm_num, by decide⟩
  · exact ⟨99, by norm_num, by decide⟩
  · exact ⟨53, by norm_num, by decide⟩
  · exact ⟨208, by norm_num, by decide⟩
  · exact ⟨51, by norm_num, by decide⟩
  · exact ⟨50, by norm_num, by decide⟩
  · exact ⟨109, by norm_num, by decide⟩
  · exact ⟨80, by norm_num, by decide⟩
  · exact ⟨71, by norm_num, by decide⟩
  · exact ⟨196, by norm_num, by decide⟩
  · exact ⟨13, by norm_num, by decide⟩
  · exact ⟨44, by norm_num, by decide⟩
  · exact ⟨91, by norm_num, by decide⟩
  · exact ⟨138, by norm_num, by decide⟩
  · exact ⟨89, by norm_num, by decide⟩
  · exact ⟨200, by norm_num, by decide⟩

set_option maxRecDepth 20000 in
private lemma block5 : ∀ n : ℕ, 440 < n → n ≤ 470 →
    ∃ m : ℕ, 0 < m ∧ m + n ∣ m.totient * n.totient := by
  intro n h1 h2
  interval_cases n
  · exact ⟨63, by norm_num, by decide⟩
  · exact ⟨70, by norm_num, by decide⟩
  · exact ⟨77, by norm_num, by decide⟩
  · exact ⟨68, by norm_num, by decide⟩
  · exact ⟨259, by norm_num, by decide⟩
  · exact ⟨146, by norm_num, by decide⟩
  · exact ⟨71, by norm_num, by decide⟩
  · exact ⟨64, by norm_num, by decide⟩
  · exact ⟨31, by norm_num, by decide⟩
  · exact ⟨30, by norm_num, by decide⟩
  · exact ⟨253, by norm_num, by decide⟩
  · exact ⟨60, by norm_num, by decide⟩
  · exact ⟨147, by norm_num, by decide⟩
  · exact ⟨224, by norm_num, by decide⟩
  · exact ⟨25, by norm_num, by decide⟩
  · exact ⟨120, by norm_num, by decide⟩
  · exact ⟨119, by norm_num, by decide⟩
  · exact ⟨94, by norm_num, by decide⟩
  · exact ⟨69, by norm_num, by decide⟩
  · exact ⟨244, by norm_num, by decide⟩
  · exact ⟨91, by norm_num, by decide⟩
  · exact ⟨98, by norm_num, by decide⟩
  · exact ⟨65, by norm_num, by decide⟩
  · exact ⟨48, by norm_num, by decide⟩
  · exact ⟨15, by norm_num, by decide⟩
  · exact ⟨158, by norm_num, by decide⟩
  · exact ⟨465, by norm_num, by decide⟩
  · exact ⟨108, by norm_num, by decide⟩
  · exact ⟨147, by norm_num, by decide⟩
  · exact ⟨174, by norm_num, by decide⟩

set_option maxRecDepth 20000 in
private lemma block6 : ∀ n : ℕ, 470 < n → n ≤ 500 →
    ∃ m : ℕ, 0 < m ∧ m + n ∣ m.totient * n.totient := by
  intro n h1 h2
  interval_cases n
  · exact ⟨105, by norm_num, by decide⟩
  · exact ⟨224, by norm_num, by decide⟩
  · exact ⟨31, by norm_num, by decide⟩
  · exact ⟨150, by norm_num, by decide⟩
  · exact ⟨5, by norm_num, by decide⟩
  · exact ⟨164, by norm_num, by decide⟩
  · exact ⟨147, by norm_num, by decide⟩
  · exact ⟨82, by norm_num, by decide⟩
  · exact ⟨238, by norm_num, by decide⟩
  · exact ⟨32, by norm_num, by decide⟩
  · exact ⟨86, by norm_num, by decide⟩
  · exact ⟨46, by norm_num, by decide⟩
  · exact ⟨45, by norm_num, by decide⟩
  · exact ⟨66, by norm_num, by decide⟩
  · exact ⟨91, by norm_num, by decide⟩
  · exact ⟨243, by norm_num, by decide⟩
  · exact ⟨161, by norm_num, by decide⟩
  · exact ⟨152, by norm_num, by decide⟩
  · exact ⟨159, by norm_num, by decide⟩
  · exact ⟨14, by norm_num, by decide⟩
  · exact ⟨83, by norm_num, by decide⟩
  · exact ⟨148, by norm_num, by decide⟩
  · exact ⟨403, by norm_num, by decide⟩
  · exact ⟨82, by norm_num, by decide⟩
  · exact ⟨145, by norm_num, by decide⟩
  · exact ⟨144, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨486, by norm_num, by decide⟩
  · exact ⟨101, by norm_num, by decide⟩
  · exact ⟨125, by norm_num, by decide⟩

set_option maxRecDepth 20000 in
private lemma block7 : ∀ n : ℕ, 500 < n → n ≤ 530 →
    ∃ m : ℕ, 0 < m ∧ m + n ∣ m.totient * n.totient := by
  intro n h1 h2
  interval_cases n
  · exact ⟨163, by norm_num, by decide⟩
  · exact ⟨123, by norm_num, by decide⟩
  · exact ⟨501, by norm_num, by decide⟩
  · exact ⟨72, by norm_num, by decide⟩
  · exact ⟨95, by norm_num, by decide⟩
  · exact ⟨44, by norm_num, by decide⟩
  · exact ⟨117, by norm_num, by decide⟩
  · exact ⟨68, by norm_num, by decide⟩
  · exact ⟨507, by norm_num, by decide⟩
  · exact ⟨258, by norm_num, by decide⟩
  · exact ⟨65, by norm_num, by decide⟩
  · exact ⟨512, by norm_num, by decide⟩
  · exact ⟨135, by norm_num, by decide⟩
  · exact ⟨254, by norm_num, by decide⟩
  · exact ⟨29, by norm_num, by decide⟩
  · exact ⟨44, by norm_num, by decide⟩
  · exact ⟨35, by norm_num, by decide⟩
  · exact ⟨22, by norm_num, by decide⟩
  · exact ⟨169, by norm_num, by decide⟩
  · exact ⟨56, by norm_num, by decide⟩
  · exact ⟨59, by norm_num, by decide⟩
  · exact ⟨150, by norm_num, by decide⟩
  · exact ⟨86, by norm_num, by decide⟩
  · exact ⟨356, by norm_num, by decide⟩
  · exact ⟨75, by norm_num, by decide⟩
  · exact ⟨260, by norm_num, by decide⟩
  · exact ⟨49, by norm_num, by decide⟩
  · exact ⟨112, by norm_num, by decide⟩
  · exact ⟨87, by norm_num, by decide⟩
  · exact ⟨110, by norm_num, by decide⟩

set_option maxRecDepth 20000 in
private lemma block8 : ∀ n : ℕ, 530 < n → n ≤ 560 →
    ∃ m : ℕ, 0 < m ∧ m + n ∣ m.totient * n.totient := by
  intro n h1 h2
  interval_cases n
  · exact ⟨165, by norm_num, by decide⟩
  · exact ⟨332, by norm_num, by decide⟩
  · exact ⟨43, by norm_num, by decide⟩
  · exact ⟨170, by norm_num, by decide⟩
  · exact ⟨313, by norm_num, by decide⟩
  · exact ⟨124, by norm_num, by decide⟩
  · exact ⟨86, by norm_num, by decide⟩
  · exact ⟨132, by norm_num, by decide⟩
  · exact ⟨21, by norm_num, by decide⟩
  · exact ⟨36, by norm_num, by decide⟩
  · exact ⟨215, by norm_num, by decide⟩
  · exact ⟨178, by norm_num, by decide⟩
  · exact ⟨87, by norm_num, by decide⟩
  · exact ⟨224, by norm_num, by decide⟩
  · exact ⟨79, by norm_num, by decide⟩
  · exact ⟨30, by norm_num, by decide⟩
  · exact ⟨69, by norm_num, by decide⟩
  · exact ⟨132, by norm_num, by decide⟩
  · exact ⟨141, by norm_num, by decide⟩
  · exact ⟨250, by norm_num, by decide⟩
  · exact ⟨277, by norm_num, by decide⟩
  · exact ⟨88, by norm_num, by decide⟩
  · exact ⟨95, by norm_num, by decide⟩
  · exact ⟨182, by norm_num, by decide⟩
  · exact ⟨21, by norm_num, by decide⟩
  · exact ⟨116, by norm_num, by decide⟩
  · exact ⟨277, by norm_num, by decide⟩
  · exact ⟨142, by norm_num, by decide⟩
  · exact ⟨17, by norm_num, by decide⟩
  · exact ⟨208, by norm_num, by decide⟩

set_option maxRecDepth 20000 in
private lemma block9 : ∀ n : ℕ, 560 < n → n ≤ 590 →
    ∃ m : ℕ, 0 < m ∧ m + n ∣ m.totient * n.totient := by
  intro n h1 h2
  interval_cases n
  · exact ⟨79, by norm_num, by decide⟩
  · exact ⟨278, by norm_num, by decide⟩
  · exact ⟨280, by norm_num, by decide⟩
  · exact ⟨172, by norm_num, by decide⟩
  · exact ⟨75, by norm_num, by decide⟩
  · exact ⟨280, by norm_num, by decide⟩
  · exact ⟨81, by norm_num, by decide⟩
  · exact ⟨104, by norm_num, by decide⟩
  · exact ⟨191, by norm_num, by decide⟩
  · exact ⟨150, by norm_num, by decide⟩
  · exact ⟨89, by norm_num, by decide⟩
  · exact ⟨68, by norm_num, by decide⟩
  · exact ⟨35, by norm_num, by decide⟩
  · exact ⟨98, by norm_num, by decide⟩
  · exact ⟨65, by norm_num, by decide⟩
  · exact ⟨192, by norm_num, by decide⟩
  · exact ⟨143, by norm_num, by decide⟩
  · exact ⟨238, by norm_num, by decide⟩
  · exact ⟨61, by norm_num, by decide⟩
  · exact ⟨316, by norm_num, by decide⟩
  · exact ⟨75, by norm_num, by decide⟩
  · exact ⟨186, by norm_num, by decide⟩
  · exact ⟨145, by norm_num, by decide⟩
  · exact ⟨172, by norm_num, by decide⟩
  · exact ⟨55, by norm_num, by decide⟩
  · exact ⟨582, by norm_num, by decide⟩
  · exact ⟨292, by norm_num, by decide⟩
  · exact ⟨84, by norm_num, by decide⟩
  · exact ⟨11, by norm_num, by decide⟩
  · exact ⟨338, by norm_num, by decide⟩

end OMAWitness248007

theorem OMA.solution : OMA.R_oeis_a248007_R1_H1_R1.H1 := by
  intro n h1 h2 h3 h4 h5
  clear h3 h4 h5
  by_cases h : n ≤ 320
  · exact OMAWitness248007.block0 n h1 h
  replace h1 : 320 < n := by omega
  by_cases h : n ≤ 350
  · exact OMAWitness248007.block1 n h1 h
  replace h1 : 350 < n := by omega
  by_cases h : n ≤ 380
  · exact OMAWitness248007.block2 n h1 h
  replace h1 : 380 < n := by omega
  by_cases h : n ≤ 410
  · exact OMAWitness248007.block3 n h1 h
  replace h1 : 410 < n := by omega
  by_cases h : n ≤ 440
  · exact OMAWitness248007.block4 n h1 h
  replace h1 : 440 < n := by omega
  by_cases h : n ≤ 470
  · exact OMAWitness248007.block5 n h1 h
  replace h1 : 470 < n := by omega
  by_cases h : n ≤ 500
  · exact OMAWitness248007.block6 n h1 h
  replace h1 : 500 < n := by omega
  by_cases h : n ≤ 530
  · exact OMAWitness248007.block7 n h1 h
  replace h1 : 530 < n := by omega
  by_cases h : n ≤ 560
  · exact OMAWitness248007.block8 n h1 h
  replace h1 : 560 < n := by omega
  exact OMAWitness248007.block9 n h1 h2
