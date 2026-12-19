import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Data.Nat.Prime.Nth

open Filter MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
namespace Steinhaus162

/-!
# A negative answer to the second question of Scottish Book Problem 162

We formalize the counterexample using two ternary vector labels
and a sum over blocks with small exceptional sets. The sequence consists of
Borel functions with values in {-1, 0, 1} and period 1/n.
-/

abbrev V (k : ℕ) := Fin (k + 7) → ZMod 3
abbrev Ix (k : ℕ) := V k × V k

def target : Set ℝ := Icc (9 / 20) (11 / 20)
def test : Set ℝ := Icc 0 (1 / 10)

section Codes
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- One frequency per coordinate, congruent to one on its own prime
and to zero on all the other primes. -/
lemma selectors (p : ι → ℕ) (prime : ∀ i, (p i).Prime) (inj : Function.Injective p) :
    ∃ a : ι → ℕ, (∀ i, (p i : ℤ) ∣ (a i : ℤ) - 1) ∧
      ∀ i j, j ≠ i → (p i : ℤ) ∣ (a j : ℤ) := by
  let b (i : ι) := ∏ j ∈ Finset.univ.erase i, p j
  refine ⟨fun i => (b i) ^ (p i - 1), fun i => ?_, fun i j hij => ?_⟩
  · have hh : (p i).Coprime (b i) := by
      unfold b
      rw [Nat.coprime_prod_right_iff]
      intro j hj
      exact (Nat.coprime_primes (prime i) (prime j)).2
        (fun e => (Finset.mem_erase.mp hj).1 (inj e.symm))
    simpa using (Nat.ModEq.pow_card_sub_one_eq_one (prime i) hh.symm).symm.dvd
  · have hd : p i ∣ b j :=
      Finset.dvd_prod_of_mem p (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)
    exact_mod_cast dvd_pow hd (Nat.sub_pos_of_lt (prime j).one_lt).ne'

def digit (a : ℕ) (x : ℝ) : ℤ := ⌊3 * Int.fract ((a : ℝ) * x)⌋

lemma digit_measurable (a : ℕ) : Measurable (digit a) :=
  (measurable_const.mul (measurable_const.mul measurable_id').fract).floor

lemma digit_bounds (a : ℕ) (x : ℝ) :
    0 ≤ digit a x ∧ digit a x ≤ 2 := by
  have hl := Int.lt_floor_add_one (3 * Int.fract ((a : ℝ) * x))
  have hu := Int.floor_le (3 * Int.fract ((a : ℝ) * x))
  have h1 := Int.fract_nonneg ((a : ℝ) * x)
  have h2 := Int.fract_lt_one ((a : ℝ) * x)
  change 3 * _ < (digit a x : ℝ) + 1 at hl
  change (digit a x : ℝ) ≤ 3 * _ at hu
  have a1 : (-1 : ℝ) < digit a x := by linarith
  have a2 : (digit a x : ℝ) < 3 := by linarith
  have a3 : -1 < digit a x := by exact_mod_cast a1
  have a4 : digit a x < 3 := by exact_mod_cast a2
  omega

lemma const_digit {a p : ℕ} {x y : ℝ} {m : ℤ}
    (hd : (p : ℤ) ∣ (a : ℤ)) (h : (p : ℝ) * (y-x) = m) :
    digit a y = digit a x := by
  obtain ⟨r, hr⟩ := hd
  have hr' : (a : ℝ) = p * (r : ℝ) := by exact_mod_cast hr
  have eq : (a : ℝ) * y = a * x + ((r*m : ℤ) : ℝ) := by
    rw [hr', Int.cast_mul, ← h]
    ring
  unfold digit
  rw [eq, Int.fract_add_intCast]

lemma different_digit {a p : ℕ} {x y : ℝ} {m : ℤ}
    (hd : (p : ℤ) ∣ (a : ℤ) - 1) (h : (p : ℝ) * (y-x) = m)
    (hx : x ∈ target) (hy : y ∈ test) :
    digit a y ≠ digit a x := by
  intro e
  obtain ⟨r,hr⟩ := hd
  have hr' : (a : ℝ) - 1 = p * (r : ℝ) := by exact_mod_cast hr
  let t : ℤ := r*m - ⌊(a : ℝ)*y⌋ + ⌊(a : ℝ)*x⌋
  have hf : Int.fract ((a : ℝ)*y) - Int.fract ((a : ℝ)*x) = y-x + t := by
    unfold t
    rw [Int.fract, Int.fract]
    push_cast
    rw [← h]
    linear_combination (y-x) * hr'
  have lo (u : ℝ) : (digit a u : ℝ) ≤ 3 * Int.fract ((a : ℝ)*u) := Int.floor_le _
  have hi (u : ℝ) : 3 * Int.fract ((a : ℝ)*u) < (digit a u : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have et : (digit a y : ℝ) = digit a x := by rw [e]
  obtain ⟨x1,x2⟩ := hx
  obtain ⟨y1,y2⟩ := hy
  have lt : 0 < (t : ℝ) := by linarith [lo y, hi x]
  have gt : (t : ℝ) < 1 := by linarith [hi y, lo x]
  have lt' : 0 < t := by exact_mod_cast lt
  have gt' : t < 1 := by exact_mod_cast gt
  omega

omit [DecidableEq ι] in
def tag {k : ℕ} (a : ι → ℕ) (w : ι → V k) (x : ℝ) : V k :=
  ∑ i, (digit (a i) x : ZMod 3) • w i

omit [DecidableEq ι] in
lemma tag_measurable {k : ℕ} (a : ι → ℕ) (w : ι → V k) :
    Measurable (tag a w) := by
  let D (x : ℝ) (i : ι) := digit (a i) x
  have hd : Measurable D := Measurable.of_eval (fun i => digit_measurable (a i))
  let W (d : ι → ℤ) := ∑ i, (d i : ZMod 3) • w i
  exact (measurable_of_countable W).comp hd

omit [DecidableEq ι] in
lemma tag_diff {k : ℕ} (a : ι → ℕ) (w : ι → V k) (i : ι) {x y : ℝ}
    (fixed : ∀ j, j ≠ i → digit (a j) y = digit (a j) x) :
    tag a w y - tag a w x =
      ((digit (a i) y : ZMod 3) - (digit (a i) x : ZMod 3)) • w i := by
  rw [tag, tag, ← Finset.sum_sub_distrib, Finset.sum_eq_single i, sub_smul]
  · intro j _ hji
    simp [fixed j hji]
  · simp

lemma sign {a : ℕ} {x y : ℝ} (h : digit a y ≠ digit a x) :
    (digit a y : ZMod 3) - (digit a x : ZMod 3) = 1 ∨
    (digit a y : ZMod 3) - (digit a x : ZMod 3) = -1 := by
  have hx := digit_bounds a x
  have hy := digit_bounds a y
  have e : digit a y - digit a x = -2 ∨ digit a y - digit a x = -1 ∨
      digit a y - digit a x = 1 ∨ digit a y - digit a x = 2 := by omega
  rw [← Int.cast_sub]
  rcases e with e | e | e | e <;> rw [e] <;> decide

end Codes

def budget (k : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ (k + 7)

lemma budget_sum :
    (∑' k : ℕ, (budget k + budget k)) < ENNReal.ofReal (1 / 20) := by
  rw [ENNReal.tsum_add]
  simp only [budget, pow_add, ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
  rw [← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_inv]

/-- Some label has a small fiber in the test interval. -/
lemma rare {k : ℕ} (g : ℝ → V k) (hg : Measurable g) :
    ∃ v, volume (test ∩ {x | g x = v}) ≤ budget k := by
  let B (v : V k) := test ∩ {x | g x = v}
  have hm (v) : MeasurableSet (B v) :=
    measurableSet_Icc.inter ((measurableSet_singleton v).preimage hg)
  have hd : Pairwise (Function.onFun Disjoint B) := by
    intro u v h
    exact Set.disjoint_left.mpr (fun x hx hy => h (hx.2.symm.trans hy.2))
  by_contra! h
  have le : (1 : ℝ≥0∞) ≤ volume test := by
    calc
      (1 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (k+7) * budget k := by
        rw [budget, ← ENNReal.inv_pow, ENNReal.mul_inv_cancel (by norm_num) (by finiteness)]
      _ ≤ ∑ _ : V k, budget k := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
          Fintype.card_fin, ZMod.card]
        exact mul_le_mul_left (by exact_mod_cast Nat.pow_le_pow_left (by decide : 2 ≤ 3) (k+7)) _
      _ ≤ ∑ v, volume (B v) := Finset.sum_le_sum fun i _ => (h i).le
      _ = volume (⋃ v, B v) := by rw [measure_iUnion hd hm, tsum_fintype]
      _ ≤ volume test := measure_mono (iUnion_subset fun _ => inter_subset_left)
  have lt : volume test < 1 := by
    rw [test, Real.volume_Icc, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    norm_num
  exact lt.not_ge le

/-- Close a cell under all integer multiples of the chosen period. -/
def orbit (n : ℕ) (F : Set ℝ) : Set ℝ :=
  ⋃ m : ℤ, (fun y : ℝ => y - (m : ℝ) / n) ⁻¹' F

lemma orbit_meas {n : ℕ} {F : Set ℝ} (hf : MeasurableSet F) :
    MeasurableSet (orbit n F) :=
  MeasurableSet.iUnion fun _ => hf.preimage (measurable_id'.sub measurable_const)

lemma orbit_per (n : ℕ) (F : Set ℝ) (x : ℝ) :
    x + 1 / (n : ℝ) ∈ orbit n F ↔ x ∈ orbit n F := by
  simp only [orbit, mem_iUnion, mem_preimage]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m-1, ?_⟩
    rw [show x - ((m-1 : ℤ) : ℝ) / n = x + 1 / (n : ℝ) - m / n by push_cast; ring]
    exact hm
  · rintro ⟨m, hm⟩
    refine ⟨m+1, ?_⟩
    rw [show x + 1 / (n : ℝ) - ((m+1 : ℤ) : ℝ) / n = x - (m : ℝ) / n by push_cast; ring]
    exact hm

/-- A block can use any unbounded supply of primes. -/
lemma block (k : ℕ) (P : ℕ → Prop) (hs : {n | P n}.Infinite)
    (hp : ∀ n, P n → n.Prime) :
    ∃ (E : ℕ → Set ℝ) (B : Set ℝ),
      (∀ n, MeasurableSet (E n)) ∧
      (∀ n (x : ℝ), x + 1 / (n : ℝ) ∈ E n ↔ x ∈ E n) ∧
      (∀ x ∈ target, ∃ n ≥ k, P n ∧ x ∈ E n) ∧
      (∀ y ∈ test, ∀ n, y ∈ E n → y ∈ B) ∧
      volume B ≤ budget k + budget k := by
  let e := Fintype.equivFin (Ix k)
  let p (i : Ix k) := Nat.nth P (k + (e i).val)
  have hP (i) : P (p i) := Nat.nth_mem_of_infinite (p := P) hs _
  have prime (i) := hp (p i) (hP i)
  have strict := Nat.nth_strictMono (p := P) hs
  have inj : Function.Injective p := by
    intro i j hij
    exact e.injective (Fin.ext (Nat.add_left_cancel (strict.injective hij)))
  have big (i) : k ≤ p i := (Nat.le_add_right k _).trans (strict.id_le _)
  obtain ⟨a, ha, ha'⟩ := selectors p prime inj
  let g := tag a Prod.fst
  let h := tag a Prod.snd
  have mg : Measurable g := tag_measurable _ _
  have mh : Measurable h := tag_measurable _ _
  obtain ⟨u, hu⟩ := rare g mg
  obtain ⟨v, hv⟩ := rare h mh
  let F (i : Ix k) := target ∩ {x | g x = u - i.1} ∩ {x | h x = v + i.2}
  let E (n : ℕ) := ⋃ i : Ix k, ⋃ _ : p i = n, orbit n (F i)
  let B := (test ∩ {y | g y = u}) ∪ (test ∩ {y | h y = v})
  refine ⟨E, B, ?_, ?_, ?_, ?_, (measure_union_le _ _).trans (add_le_add hu hv)⟩
  · intro n
    refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => orbit_meas ?_
    exact (measurableSet_Icc.inter ((measurableSet_singleton _).preimage mg)).inter
      ((measurableSet_singleton _).preimage mh)
  · intro n x
    simp only [E, mem_iUnion, orbit_per]
  · intro x hx
    let i : Ix k := (u - g x, h x - v)
    refine ⟨p i, big i, hP i, mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨rfl, ?_⟩⟩⟩
    refine mem_iUnion.mpr ⟨(0 : ℤ), ?_⟩
    simp only [mem_preimage, Int.cast_zero, zero_div, sub_zero]
    exact ⟨⟨hx, show g x = u - (u - g x) by abel⟩, show h x = v + (h x - v) by abel⟩
  · intro y hy n hn
    simp only [E, orbit, mem_iUnion, mem_preimage] at hn
    obtain ⟨i, rfl, m, hF⟩ := hn
    let x := y - (m : ℝ) / p i
    have hx : x ∈ target := hF.1.1
    have hxg : g x = u - i.1 := hF.1.2
    have hxh : h x = v + i.2 := hF.2
    have hxy : (p i : ℝ) * (y-x) = m := by
      have hnz : (p i : ℝ) ≠ 0 := by exact_mod_cast (prime i).ne_zero
      dsimp [x]
      field_simp
      ring
    have fixed (j) (hji : j ≠ i) := const_digit (ha' i j hji) hxy
    rcases sign (different_digit (ha i) hxy hx hy) with plus | minus
    · have eq := tag_diff a Prod.fst i fixed
      rw [plus, one_smul] at eq
      change g y - g x = i.1 at eq
      left
      refine ⟨hy, show g y = u from ?_⟩
      rw [sub_eq_iff_eq_add.mp eq, hxg]
      abel
    · have eq := tag_diff a Prod.snd i fixed
      rw [minus, neg_one_smul] at eq
      change h y - h x = -i.2 at eq
      right
      refine ⟨hy, show h y = v from ?_⟩
      rw [sub_eq_iff_eq_add.mp eq, hxh]
      abel

/-- Assemble the blocks. Each index keeps its own period even when used again. -/
lemma assemble (P : ℕ → Prop) (hs : {n | P n}.Infinite) (hp : ∀ n, P n → n.Prime) :
    ∃ (U : ℕ → Set ℝ) (B : Set ℝ),
      (∀ n, MeasurableSet (U n)) ∧
      (∀ n (x : ℝ), x + 1 / (n : ℝ) ∈ U n ↔ x ∈ U n) ∧
      (∀ x ∈ target, ∀ k, ∃ n ≥ k, P n ∧ x ∈ U n) ∧
      (∀ y ∈ test, y ∉ B → ∀ n, y ∉ U n) ∧
      volume B < ENNReal.ofReal (1 / 20) := by
  choose E B hm hper hit small vol using fun k => block k P hs hp
  refine ⟨fun n => ⋃ k, E k n, ⋃ k, B k, fun n => MeasurableSet.iUnion (fun k => hm k n),
    ?_, ?_, ?_, lt_of_le_of_lt ((measure_iUnion_le B).trans (ENNReal.tsum_le_tsum vol))
      budget_sum⟩
  · intro n x
    simp only [mem_iUnion, hper]
  · intro x hx k
    obtain ⟨n, hn, pn, h⟩ := hit k x hx
    exact ⟨n, hn, pn, mem_iUnion.mpr ⟨k, h⟩⟩
  · intro y hy hyB n hn
    obtain ⟨k, hk⟩ := mem_iUnion.mp hn
    exact hyB (mem_iUnion.mpr ⟨k, small k y hy n hk⟩)

lemma two_supplies :
    ∃ P Q : ℕ → Prop, {n | P n}.Infinite ∧ {n | Q n}.Infinite ∧
      (∀ n, P n → n.Prime) ∧ (∀ n, Q n → n.Prime) ∧ (∀ n, Q n → ¬P n) := by
  let r := Nat.nth Nat.Prime
  have hi : Function.Injective r := Nat.nth_injective Nat.infinite_setOfPred_prime
  have hp (m) : (r m).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  let p (m : ℕ) := r (2*m)
  let q (m : ℕ) := r (2*m+1)
  refine ⟨fun n => n ∈ Set.range p, fun n => n ∈ Set.range q,
    Set.infinite_range_of_injective (f := p) ?_,
    Set.infinite_range_of_injective (f := q) ?_, ?_, ?_, ?_⟩
  · intro i j h
    have : 2*i = 2*j := hi h
    omega
  · intro i j h
    have : 2*i+1 = 2*j+1 := hi h
    omega
  · rintro _ ⟨i, rfl⟩
    exact hp _
  · rintro _ ⟨i, rfl⟩
    exact hp _
  · rintro _ ⟨i, rfl⟩ ⟨j, h⟩
    have : 2*j = 2*i+1 := hi h
    omega

lemma separated {B : Set ℝ} (hb : volume B < volume test)
    {g : ℝ → ℝ} (onA : ∀ x ∈ target, g x ≠ 0)
    (onD : ∀ y ∈ test, y ∉ B → g y = 0) :
    ¬ ∃ c : ℝ, ∀ᵐ x : ℝ, g x = c := by
  rintro ⟨c, hc⟩
  let N := {x | ¬ g x = c}
  have hn : volume N = 0 := ae_iff.mp hc
  have hA : 0 < volume target := by
    rw [target, Real.volume_Icc, ENNReal.ofReal_pos]
    norm_num
  obtain ⟨x, hx, hxN⟩ := Set.not_subset.mp
    (show ¬target ⊆ N from fun sub => hA.ne' (measure_mono_null sub hn))
  have ht : volume (B ∪ N) < volume test := by
    apply lt_of_le_of_lt (measure_union_le B N)
    rw [hn, add_zero]
    exact hb
  obtain ⟨y, hy, hyN⟩ := Set.not_subset.mp
    (show ¬test ⊆ B ∪ N from fun sub => ht.not_ge (measure_mono sub))
  have ex : g x = c := Classical.byContradiction fun h => hxN h
  have ey : g y = c := Classical.byContradiction fun h => hyN (Or.inr h)
  exact onA x hx (ex.trans (ey.symm.trans (onD y hy (fun h => hyN (Or.inl h)))))

/-- A single sequence witnesses failure of both constancy assertions. -/
theorem counterexample :
    ∃ f : ℕ → ℝ → ℝ, (∀ n, Measurable (f n)) ∧
      (∀ n x, f n x = -1 ∨ f n x = 0 ∨ f n x = 1) ∧
      (∀ n, Function.Periodic (f n) (1 / (n : ℝ))) ∧
      (¬ ∃ c : ℝ, ∀ᵐ x : ℝ, limsup (fun n : ℕ => f n x) atTop = c) ∧
      (¬ ∃ c : ℝ, ∀ᵐ x : ℝ, liminf (fun n : ℕ => f n x) atTop = c) := by
  classical
  obtain ⟨P, Q, hs, ht, hp, hq, hdis⟩ := two_supplies
  obtain ⟨U, B, mu, pu, hitU, missU, volB⟩ := assemble P hs hp
  obtain ⟨W, C, mw, pw, hitW, missW, volC⟩ := assemble Q ht hq
  let f (n : ℕ) (x : ℝ) : ℝ :=
    if P n then (if x ∈ U n then 1 else 0) else (if x ∈ W n then -1 else 0)
  have vals (n x) : f n x = -1 ∨ f n x = 0 ∨ f n x = 1 := by
    unfold f
    split_ifs <;> simp
  have bound (n x) : -1 ≤ f n x ∧ f n x ≤ 1 := by
    rcases vals n x with h | h | h <;> rw [h] <;> norm_num
  have hb : volume (B ∪ C) < volume test := by
    apply lt_of_le_of_lt (measure_union_le B C)
    apply lt_of_lt_of_eq (ENNReal.add_lt_add volB volC)
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), test, Real.volume_Icc]
    norm_num
  have zero (y) (hy : y ∈ test) (h : y ∉ B ∪ C) : (fun n => f n y) = fun _ => 0 := by
    funext n
    simp [f, missU y hy (fun hB => h (Or.inl hB)) n, missW y hy (fun hC => h (Or.inr hC)) n]
  refine ⟨f, ?_, vals, ?_, separated hb ?_ ?_, separated hb ?_ ?_⟩
  · intro n
    by_cases pn : P n
    · simp only [f, ite_eq_left pn]
      exact Measurable.ite (mu n) measurable_const measurable_const
    · simp only [f, ite_eq_right pn]
      exact Measurable.ite (mw n) measurable_const measurable_const
  · intro n x
    simp only [f, pu, pw]
  · intro x hx
    have hit : ∃ᶠ n : ℕ in atTop, 1 ≤ f n x := by
      refine frequently_atTop.mpr fun k => ?_
      obtain ⟨n, hn, pn, hu⟩ := hitU x hx k
      exact ⟨n, hn, by simp [f, pn, hu]⟩
    have le := le_limsup_of_frequently_le hit
      (isBoundedUnder_of_eventually_le (Eventually.of_forall (fun n => (bound n x).2)))
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one le)
  · intro y hy h
    simp only [zero y hy h, limsup_const]
  · intro x hx
    have hit : ∃ᶠ n : ℕ in atTop, f n x ≤ -1 := by
      refine frequently_atTop.mpr fun k => ?_
      obtain ⟨n, hn, qn, hw⟩ := hitW x hx k
      exact ⟨n, hn, by simp [f, hdis n qn, hw]⟩
    have le := liminf_le_of_frequently_le hit
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall (fun n => (bound n x).1)))
    exact ne_of_lt (lt_of_le_of_lt le (by norm_num))
  · intro y hy h
    simp only [zero y hy h, liminf_const]

/-- Negation of the general assertion in the second part of Problem 162.
The first part, on dilates of a single fixed function, is a separate question. -/
theorem not_general :
    ¬ (∀ f : ℕ → ℝ → ℝ, (∀ n, Measurable (f n)) →
      (∃ C : ℝ, ∀ (n : ℕ) (x : ℝ), |f n x| ≤ C) →
      (∀ n : ℕ, 1 ≤ n → Function.Periodic (f n) (1 / (n : ℝ))) →
      (∃ c : ℝ, ∀ᵐ x : ℝ, limsup (fun n : ℕ => f n x) atTop = c) ∧
      (∃ c : ℝ, ∀ᵐ x : ℝ, liminf (fun n : ℕ => f n x) atTop = c)) := by
  intro h
  obtain ⟨f, hm, vals, hper, hsup, _⟩ := counterexample
  have bound (n x) : |f n x| ≤ 1 := by
    rcases vals n x with e | e | e <;> rw [e] <;> norm_num
  exact hsup (h f hm ⟨1, bound⟩ (fun n _ => hper n)).1

#print axioms counterexample
#print axioms not_general

end Steinhaus162
