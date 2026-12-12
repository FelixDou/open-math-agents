import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R3
import Mathlib

-- Credit: @FelixDou
/-
# Odd mixed triples with no odd shortcut predecessor

For a shortcut-invariant binary label f, write b(k) for disagreement between
2k + 1 and 2k + 2, and p(k) for disagreement between 2k + 1 and 4k + 3.
The identities are
  b(2k + 1) = b(k) XOR p(k),    b(4k + 2) = p(k),
  b(4k)   = b(3k),            p(3k + 2) = p(2k + 1).
The first three partition all indices of b. The last covers p on k = 2 mod 3.
Weight these identities by the reciprocal of the index. A finite inequality
on eighteen residue classes pays for all four terms and an extra b(k).
The only terms requiring a source are b(k)=0, p(k)=1, k not 2 mod 3.
These are exactly mixed triples at n=2k + 1 with n not 2 mod 3.
The two hypotheses bound these sources separately for n = 1 and n = 3 mod 6.

For each N, transfer bounds the sum of b(k) / k for 0 < k < N by 25
times the sum of 1 / k over source indices in that same interval. A mixed
triple at any n forces b(n) = 1. After changing to the k + 1 denominators,
source_bound gives a factor of 50 and allows one extra term at n = 0.
No density theorem or unproved assertion is used to obtain either inequality.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H2_R3

open CollatzConjecture Classical Finset
open OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3

/- A local inequality. The factors 6, 3, 9 and 8 are twelve times
the reciprocal expansion factors 1 / 2, 1 / 4, 3 / 4 and 2 / 3 respectively.
The tables w and q are integer weights for the two comparisons.
The common modulus 108 handles the divisions by 2 and 3. An integer
optimization suggested the weights. The kernel checks all 432 cases.
Dividing the source allowance 4800 by the surplus 192 gives 25. -/
set_option maxHeartbeats 4000000 in
lemma local_budget (w q : ℕ → ℕ)
    (hw : w = fun n =>
      [388, 162, 32, 292, 224, 32, 152, 174, 32, 415, 162, 32, 271, 224, 32, 152, 92, 32][n % 18]?.getD 0)
    (hq : q = fun n =>
      [0, 0, 57, 0, 0, 150, 0, 0, 39, 0, 0, 135, 0, 0, 72, 0, 0, 117][n % 18]?.getD 0)
    (k b p : ℕ) (hb : b ≤ 1) (hp : p ≤ 1) :
    6 * w (2 * k + 1) * (if b = p then 0 else 1) + 3 * w (4 * k + 2) * p +
    (if k % 3 = 0 then 9 * w (4 * (k / 3)) * b else 0) +
    (if k % 2 = 1 then 8 * q ((3 * k + 1) / 2) * p else 0) + 192 * b ≤
    12 * (w k * b + q k * p) + (if k % 3 ≠ 2 ∧ b = 0 ∧ p = 1 then 4800 else 0) := by
  have tab : ∀ i : Fin 108, ∀ x y : Fin 2,
      6 * w (2 * i.val + 1) * (if x.val = y.val then 0 else 1) + 3 * w (4 * i.val + 2) * y.val +
      (if i.val % 3 = 0 then 9 * w (4 * (i.val / 3)) * x.val else 0) +
      (if i.val % 2 = 1 then 8 * q ((3 * i.val + 1) / 2) * y.val else 0) + 192 * x.val ≤
      12 * (w i.val * x.val + q i.val * y.val) +
      (if i.val % 3 ≠ 2 ∧ x.val = 0 ∧ y.val = 1 then 4800 else 0) := by
    rw [hw, hq]
    decide +kernel
  have wcong : ∀ a b, a % 18 = b % 18 → w a = w b := by
    intro a b h
    rw [hw]
    simp only [h]
  have qcong : ∀ a b, a % 18 = b % 18 → q a = q b := by
    intro a b h
    rw [hq]
    simp only [h]
  have ht := tab ⟨k % 108, by omega⟩ ⟨b, by omega⟩ ⟨p, by omega⟩
  dsimp only at ht
  have shift : (3 * k + 1) / 2 = (3 * (k % 108) + 1) / 2 + 162 * (k / 108) := by omega
  have hshift : ((3 * (k % 108) + 1) / 2) % 18 = ((3 * k + 1) / 2) % 18 := by
    rw [shift, show 162 * (k / 108) = (9 * (k / 108)) * 18 by ring, Nat.add_mul_mod_self_right]
  rw [wcong (2 * (k % 108) + 1) (2 * k + 1) (by omega), wcong (4 * (k % 108) + 2) (4 * k + 2) (by omega),
      wcong (4 * (k % 108 / 3)) (4 * (k / 3)) (by omega), qcong ((3 * (k % 108) + 1) / 2) ((3 * k + 1) / 2) hshift,
      wcong (k % 108) k (by omega), qcong (k % 108) k (by omega),
      show k % 108 % 3 = k % 3 by omega, show k % 108 % 2 = k % 2 by omega] at ht
  exact ht

/-- Send the terms of one progression injectively to their parent indices. -/
lemma push (u v j : ℕ → ℕ) (S : ℕ → Prop) [DecidablePred S]
    (hsmall : ∀ n, S n → j n ≤ n)
    (hinj : ∀ a b, S a → S b → j a = j b → a = b)
    (hz : ∀ n, S n → j n = 0 → u n = 0)
    (h : ∀ n, S n → u n * j n ≤ v (j n) * n) (N : ℕ) :
    (∑ n ∈ range N, if S n then (u n : ℝ) / n else 0) ≤
      ∑ k ∈ range N, (v k : ℝ) / k := by
  let s := (range N).filter S
  have hi : Set.InjOn j ↑s := by
    intro a ha b hb he
    exact hinj a b (mem_filter.mp ha).2 (mem_filter.mp hb).2 he
  have hs : s.image j ⊆ range N := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    obtain ⟨hlt, hn⟩ := mem_filter.mp hn
    exact mem_range.mpr (lt_of_le_of_lt (hsmall n hn) (mem_range.mp hlt))
  rw [← sum_filter]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun k => (v k : ℝ) / k)
    hs (by intros; positivity))
  rw [sum_image hi]
  apply sum_le_sum
  intro n hn
  have sn := (mem_filter.mp hn).2
  by_cases hj : j n = 0
  · rw [hz n sn hj, hj]
    simp
  have hn' : 0 < n := lt_of_lt_of_le (Nat.pos_of_ne_zero hj) (hsmall n sn)
  apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < n)
    (by positivity : (0 : ℝ) < j n)).mpr
  exact_mod_cast h n sn

/- Split the odd boundaries into three disjoint classes. The last class
is represented by the indices divisible by three on the parent side. -/
set_option maxHeartbeats 1200000 in
lemma incoming (w b p : ℕ → ℕ) (z : b 0 = 0) (zp : p 0 = 0)
    (ha : ∀ k, b (2 * k + 1) = if b k = p k then 0 else 1)
    (hc : ∀ k, b (4 * k + 2) = p k)
    (hd : ∀ k, b (4 * k) = b (3 * k)) (N : ℕ) :
    (∑ i ∈ range N, ((12 * w i * b i : ℕ) : ℝ) / i) ≤
      (∑ k ∈ range N, ((6 * w (2 * k + 1) * b (2 * k + 1) : ℕ) : ℝ) / k) +
      (∑ k ∈ range N, ((3 * w (4 * k + 2) * p k : ℕ) : ℝ) / k) +
      (∑ k ∈ range N, ((if k % 3 = 0 then 9 * w (4 * (k / 3)) * b k else 0 : ℕ) : ℝ) / k) := by
  let u := fun i => 12 * w i * b i
  have a := push u (fun k => 6 * w (2 * k + 1) * b (2 * k + 1)) (fun i => i / 2)
    (fun i => i % 2 = 1) (by intros; omega) (by intros; omega)
    (by
      intro i hi h
      have : i = 1 := by omega
      subst i
      have h1 := ha 0
      simp [z, zp] at h1
      simp [u, h1])
    (by
      intro i hi
      obtain ⟨k, rfl⟩ : ∃ k, i = 2 * k + 1 := ⟨i / 2, by omega⟩
      dsimp only [u]
      rw [show (2 * k + 1) / 2 = k by omega]
      nlinarith [Nat.zero_le (w (2 * k + 1) * b (2 * k + 1))]) N
  have c := push u (fun k => 3 * w (4 * k + 2) * p k) (fun i => i / 4)
    (fun i => i % 4 = 2) (by intros; omega) (by intros; omega)
    (by
      intro i hi h
      have : i = 2 := by omega
      subst i
      have h2 := hc 0
      simp [zp] at h2
      simp [u, h2])
    (by
      intro i hi
      obtain ⟨k, rfl⟩ : ∃ k, i = 4 * k + 2 := ⟨i / 4, by omega⟩
      dsimp only [u]
      rw [hc, show (4 * k + 2) / 4 = k by omega]
      nlinarith [Nat.zero_le (w (4 * k + 2) * p k)]) N
  have d := push u (fun k => if k % 3 = 0 then 9 * w (4 * (k / 3)) * b k else 0)
    (fun i => 3 * (i / 4)) (fun i => i % 4 = 0) (by intros; omega) (by intros; omega)
    (by intro i hi h; rw [show i = 0 by omega]; simp [u, z])
    (by
      intro i hi
      obtain ⟨k, rfl⟩ : ∃ k, i = 4 * k := ⟨i / 4, by omega⟩
      dsimp only [u]
      rw [hd, show 4 * k / 4 = k by omega, if_pos (show 3 * k % 3 = 0 by omega),
        show 3 * k / 3 = k by omega]
      exact le_of_eq (by ring)) N
  refine le_trans ?_ (add_le_add (add_le_add a c) d)
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  dsimp only [u]
  split_ifs <;> (first | omega | simp)

/-- The p weight is supported on k congruent to two modulo three. -/
lemma incoming_p (q p : ℕ → ℕ) (hs : ∀ i, i % 3 ≠ 2 → q i = 0)
    (hp : ∀ k, p (3 * k + 2) = p (2 * k + 1)) (N : ℕ) :
    (∑ i ∈ range N, ((12 * q i * p i : ℕ) : ℝ) / i) ≤
      (∑ k ∈ range N, ((if k % 2 = 1 then 8 * q ((3 * k + 1) / 2) * p k else 0 : ℕ) : ℝ) / k) := by
  have d := push (fun i => 12 * q i * p i)
    (fun k => if k % 2 = 1 then 8 * q ((3 * k + 1) / 2) * p k else 0)
    (fun i => 2 * (i / 3) + 1) (fun i => i % 3 = 2)
    (by intros; omega) (by intros; omega) (by intros; omega)
    (by
      intro i hi
      obtain ⟨k, rfl⟩ : ∃ k, i = 3 * k + 2 := ⟨i / 3, by omega⟩
      rw [hp, show (3 * k + 2) / 3 = k by omega, if_pos (show (2 * k + 1) % 2 = 1 by omega),
        show (3 * (2 * k + 1) + 1) / 2 = 3 * k + 2 by omega]
      nlinarith [Nat.zero_le (q (3 * k + 2) * p (2 * k + 1))]) N
  refine le_trans ?_ d
  apply sum_le_sum
  intro i _
  by_cases hi : i % 3 = 2
  · rw [if_pos hi]
  · simp [hi, hs i hi]

/- Quantitative transfer for every prefix, with no asymptotic inputs. -/
set_option maxHeartbeats 1800000 in
lemma transfer (b p : ℕ → ℕ) (hb : ∀ k, b k ≤ 1) (hp : ∀ k, p k ≤ 1)
    (z : b 0 = 0) (zp : p 0 = 0)
    (ha : ∀ k, b (2 * k + 1) = if b k = p k then 0 else 1)
    (hc : ∀ k, b (4 * k + 2) = p k)
    (hd : ∀ k, b (4 * k) = b (3 * k))
    (ht : ∀ k, p (3 * k + 2) = p (2 * k + 1)) (N : ℕ) :
    (∑ i ∈ range N, (b i : ℝ) / i) ≤
      ∑ k ∈ range N, ((if k % 3 ≠ 2 ∧ b k = 0 ∧ p k = 1 then 25 else 0 : ℕ) : ℝ) / k := by
  let w : ℕ → ℕ := fun n =>
      [388, 162, 32, 292, 224, 32, 152, 174, 32, 415, 162, 32, 271, 224, 32, 152, 92, 32][n % 18]?.getD 0
  let q : ℕ → ℕ := fun n =>
      [0, 0, 57, 0, 0, 150, 0, 0, 39, 0, 0, 135, 0, 0, 72, 0, 0, 117][n % 18]?.getD 0
  have hs : ∀ i, i % 3 ≠ 2 → q i = 0 := by
    intro i hi
    have hh : i % 18 = 0 ∨ i % 18 = 1 ∨ i % 18 = 3 ∨ i % 18 = 4 ∨ i % 18 = 6 ∨ i % 18 = 7 ∨
        i % 18 = 9 ∨ i % 18 = 10 ∨ i % 18 = 12 ∨ i % 18 = 13 ∨ i % 18 = 15 ∨ i % 18 = 16 := by omega
    dsimp [q]
    rcases hh with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> rfl
  have H := add_le_add (incoming w b p z zp ha hc hd N) (incoming_p q p hs ht N)
  let S : ℝ := (∑ i ∈ range N, ((12 * w i * b i : ℕ) : ℝ) / i) +
          (∑ i ∈ range N, ((12 * q i * p i : ℕ) : ℝ) / i)
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 192)
  suffices S + 192 * (∑ i ∈ range N, (b i : ℝ) / i) ≤
      S + 192 * ∑ k ∈ range N, ((if k % 3 ≠ 2 ∧ b k = 0 ∧ p k = 1 then 25 else 0 : ℕ) : ℝ) / k from
    le_of_add_le_add_left this
  dsimp only [S]
  refine le_trans (add_le_add H (le_refl _)) ?_
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro k _
  have h := local_budget w q rfl rfl k (b k) (p k) (hb k) (hp k)
  rw [← ha, mul_add, ← mul_assoc 12, ← mul_assoc 12 (q k)] at h
  rw [show (if k % 3 ≠ 2 ∧ b k = 0 ∧ p k = 1 then 4800 else 0 : ℕ) =
    192 * (if k % 3 ≠ 2 ∧ b k = 0 ∧ p k = 1 then 25 else 0) by split <;> rfl] at h
  have hr := (Nat.cast_le (α := ℝ)).mpr h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hr
  simp only [Nat.cast_mul, Nat.cast_ofNat, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right hr (by positivity)

/-- A double application of the shortcut identities. -/
lemma four_one (f : ℕ → Prop) (he : ∀ n, f (2 * n) ↔ f n)
    (ho : ∀ n, f (2 * n + 1) ↔ f (3 * n + 2)) (k : ℕ) : f (4 * k + 1) ↔ f (3 * k + 1) := by
  rw [show 4 * k + 1 = 2 * (2 * k) + 1 by omega, ho, show 3 * (2 * k) + 2 = 2 * (3 * k + 1) by omega, he]

lemma oddTransport (f : ℕ → Prop) (he : ∀ n, f (2 * n) ↔ f n)
    (ho : ∀ n, f (2 * n + 1) ↔ f (3 * n + 2)) (k : ℕ) :
    (f (8 * k + 1) ↔ f (8 * k + 2)) ↔ (f (6 * k + 1) ↔ f (6 * k + 2)) := by
  rw [show 8 * k + 1 = 4 * (2 * k) + 1 by omega, four_one f he ho,
    show 3 * (2 * k) + 1 = 6 * k + 1 by omega, show 8 * k + 2 = 2 * (4 * k + 1) by omega, he,
    four_one f he ho, show 6 * k + 2 = 2 * (3 * k + 1) by omega, he]

lemma recurrences (f : ℕ → Prop) (he : ∀ n, f (2 * n) ↔ f n)
    (ho : ∀ n, f (2 * n + 1) ↔ f (3 * n + 2)) (b p : ℕ → ℕ)
    (hb : ∀ k, b k = if f (2 * k + 1) ↔ f (2 * k + 2) then 0 else 1)
    (hp : ∀ k, p k = if f (2 * k + 1) ↔ f (4 * k + 3) then 0 else 1) :
    (∀ k, b (2 * k + 1) = if b k = p k then 0 else 1) ∧
    (∀ k, b (4 * k + 2) = p k) ∧ (∀ k, b (4 * k) = b (3 * k)) ∧
    (∀ k, p (3 * k + 2) = p (2 * k + 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    rw [hb, hb, hp, show 2 * (2 * k + 1) + 1 = 4 * k + 3 by omega,
      show 2 * (2 * k + 1) + 2 = 2 * (2 * k + 2) by omega, he (2 * k + 2)]
    by_cases a : f (2 * k + 1) <;> by_cases c : f (2 * k + 2) <;> by_cases d : f (4 * k + 3) <;>
      simp [a, c, d]
  · intro k
    rw [hb, hp, show 2 * (4 * k + 2) + 1 = 4 * (2 * k + 1) + 1 by omega, four_one f he ho,
      show 2 * (4 * k + 2) + 2 = 2 * (4 * k + 3) by omega, he (4 * k + 3),
      show 3 * (2 * k + 1) + 1 = 2 * (3 * k + 2) by omega, he (3 * k + 2), ho k]
  · intro k
    rw [hb, hb, show 2 * (4 * k) + 1 = 8 * k + 1 by omega, show 2 * (4 * k) + 2 = 8 * k + 2 by omega,
      show 2 * (3 * k) + 1 = 6 * k + 1 by omega, show 2 * (3 * k) + 2 = 6 * k + 2 by omega]
    simp only [oddTransport f he ho]
  · intro k
    rw [hp, hp, show 2 * (2 * k + 1) + 1 = 4 * k + 3 by omega,
      show 4 * (2 * k + 1) + 3 = 2 * (4 * k + 3) + 1 by omega, ho (4 * k + 3),
      show 4 * k + 3 = 2 * (2 * k + 1) + 1 by omega, ho (2 * k + 1)]
    ring_nf

/- A finite-prefix comparison, valid for every invariant two-coloring
with the same colors at 1 and 3. -/
set_option maxHeartbeats 1800000 in
lemma source_bound (f : ℕ → Prop) (he : ∀ n, f (2 * n) ↔ f n)
    (ho : ∀ n, f (2 * n + 1) ↔ f (3 * n + 2)) (hz : f 1 ↔ f 3) (N : ℕ) :
    (∑ n ∈ range N, if (f n ↔ f (n + 1)) ∧ ¬ (f n ↔ f (3 * n + 2))
      then (1 : ℝ) / (n + 1) else 0) ≤
    1 + 50 * ((∑ k ∈ range N, if k % 3 = 0 ∧ (f (2 * k + 1) ↔ f (2 * k + 2)) ∧
        ¬ (f (2 * k + 1) ↔ f (4 * k + 3)) then (1 : ℝ) / (k + 1) else 0) +
      (∑ k ∈ range N, if k % 3 = 1 ∧ (f (2 * k + 1) ↔ f (2 * k + 2)) ∧
        ¬ (f (2 * k + 1) ↔ f (4 * k + 3)) then (1 : ℝ) / (k + 1) else 0)) := by
  let b := fun k : ℕ => if f (2 * k + 1) ↔ f (2 * k + 2) then (0 : ℕ) else 1
  let p := fun k : ℕ => if f (2 * k + 1) ↔ f (4 * k + 3) then (0 : ℕ) else 1
  have hb : ∀ k, b k ≤ 1 := by intro k; unfold b; split <;> decide
  have hp : ∀ k, p k ≤ 1 := by intro k; unfold p; split <;> decide
  have z : b 0 = 0 := if_pos (he 1).symm
  have zp : p 0 = 0 := if_pos hz
  obtain ⟨ha, hc, hd, ht⟩ := recurrences f he ho b p (fun _ => rfl) (fun _ => rfl)
  have H := transfer b p hb hp z zp ha hc hd ht N
  have H0 : (∑ n ∈ range N, if n = 0 then (1 : ℝ) else 0) ≤ 1 := by
    rw [Finset.sum_ite_eq']
    split <;> norm_num
  refine le_trans ?_ (add_le_add H0 (le_trans H ?_))
  · rw [← sum_add_distrib]
    apply sum_le_sum
    intro n _
    by_cases h : (f n ↔ f (n + 1)) ∧ ¬ (f n ↔ f (3 * n + 2))
    · rw [if_pos h]
      by_cases hn : n = 0
      · simp [hn]
      have hne : ¬ (f (2 * n + 1) ↔ f (2 * n + 2)) := by
        intro eq
        rw [ho, show 2 * n + 2 = 2 * (n + 1) by omega, he] at eq
        exact h.2 (h.1.trans eq.symm)
      rw [if_neg hn, zero_add, show b n = 1 from if_neg hne, Nat.cast_one]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · rw [if_neg h]
      split <;> positivity
  · rw [← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro k _
    by_cases h : k % 3 ≠ 2 ∧ b k = 0 ∧ p k = 1
    · rw [if_pos h]
      have hm : (f (2 * k + 1) ↔ f (2 * k + 2)) ∧ ¬ (f (2 * k + 1) ↔ f (4 * k + 3)) := by
        simpa [b, p] using h.2
      have hdiv : ((25 : ℕ) : ℝ) / k ≤ 50 * (1 / ((k : ℝ) + 1)) := by
        by_cases hk : k = 0
        · norm_num [hk]
        have hk' : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk
        push_cast
        field_simp
        linarith
      have hr : k % 3 = 0 ∨ k % 3 = 1 := by omega
      have hm' : ¬ (f (2 * k + 2) ↔ f (4 * k + 3)) := fun h' => hm.2 (hm.1.trans h')
      rcases hr with hr | hr <;> simpa [hr, hm.1, hm.2, hm'] using hdiv
    · rw [if_neg h, Nat.cast_zero, zero_div]
      split_ifs <;> positivity

/-- The odd mixed triples at n congruent to 1 modulo 6. -/
def H1 : Prop :=
  ∃ C : ℝ, ∀ N : ℕ,
    (∑ k ∈ range N,
      if k % 3 = 0 ∧
        ((∃ t : ℕ, collatzStep^[t] (2 * k + 1) = 1) ↔ (∃ t : ℕ, collatzStep^[t] (2 * k + 2) = 1)) ∧
        ¬ ((∃ t : ℕ, collatzStep^[t] (2 * k + 1) = 1) ↔ (∃ t : ℕ, collatzStep^[t] (4 * k + 3) = 1))
      then (1 : ℝ) / (k + 1) else 0) ≤ C

/-- The odd mixed triples at n congruent to 3 modulo 6. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ N : ℕ,
    (∑ k ∈ range N,
      if k % 3 = 1 ∧
        ((∃ t : ℕ, collatzStep^[t] (2 * k + 1) = 1) ↔ (∃ t : ℕ, collatzStep^[t] (2 * k + 2) = 1)) ∧
        ¬ ((∃ t : ℕ, collatzStep^[t] (2 * k + 1) = 1) ↔ (∃ t : ℕ, collatzStep^[t] (4 * k + 3) = 1))
      then (1 : ℝ) / (k + 1) else 0) ≤ C

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3.H2 := by
  rintro ⟨C, hC⟩ ⟨D, hD⟩
  refine ⟨1 + 50 * (C + D), fun N => ?_⟩
  let f : ℕ → Prop := fun n => ∃ t, collatzStep^[t] n = 1
  have h : f 1 ↔ f 3 := ⟨fun _ => ⟨7, by decide⟩, fun _ => ⟨0, rfl⟩⟩
  exact le_trans (source_bound f basin_double_iff basin_odd_iff h N)
    (add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left (add_le_add (hC N) (hD N)) (by norm_num)))

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H2_R3
