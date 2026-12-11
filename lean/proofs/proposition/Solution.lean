import Target
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ring
import Mathlib.Tactic.WLOG

/-- Powers in a finite residue ring are periodic from some exponent onward. -/
private lemma eventual_pow_period (n : ℕ) (hn : n ≠ 0) :
    ∃ start period : ℕ, 0 < period ∧
      ∀ e : ℕ, start ≤ e → ∀ k : ℕ,
        (10 : ZMod n) ^ (e + period * k) = (10 : ZMod n) ^ e := by
  let : NeZero n := ⟨hn⟩
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun e : ℕ => (10 : ZMod n) ^ e)
  wlog hlt : a < b generalizing a b
  · exact this b a (Ne.symm hab) heq.symm (by omega)
  refine ⟨a, b - a, by omega, fun e he k => ?_⟩
  have hstep (j : ℕ) (hj : a ≤ j) :
      (10 : ZMod n) ^ (j + (b - a)) = (10 : ZMod n) ^ j := by
    calc
      _ = (10 : ZMod n) ^ (b + (j - a)) := by congr 1; omega
      _ = (10 : ZMod n) ^ (a + (j - a)) := by rw [pow_add, pow_add, heq]
      _ = (10 : ZMod n) ^ j := by congr 1; omega
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, hstep _ (by omega), ih]

private def repeatDigits (word : List ℕ) (k : ℕ) : List ℕ :=
  (List.replicate k word).flatten

private lemma ofDigits_repeat_mod {n : ℕ} (word : List ℕ)
    (h : (10 : ZMod n) ^ word.length * ((Nat.ofDigits 10 word : ℕ) : ZMod n) =
      ((Nat.ofDigits 10 word : ℕ) : ZMod n)) (k : ℕ) :
    ((Nat.ofDigits 10 (repeatDigits word k) : ℕ) : ZMod n) =
      (k : ZMod n) * ((Nat.ofDigits 10 word : ℕ) : ZMod n) := by
  induction k with
  | zero => simp [repeatDigits]
  | succ k ih =>
    change ((Nat.ofDigits 10 (word ++ repeatDigits word k) : ℕ) : ZMod n) = _
    rw [Nat.ofDigits_append, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ih, Nat.cast_succ]
    simp only [Nat.cast_add, Nat.cast_ofNat]
    calc
      _ = ((Nat.ofDigits 10 word : ℕ) : ZMod n) +
          (k : ZMod n) * ((10 : ZMod n) ^ word.length * ((Nat.ofDigits 10 word : ℕ) : ZMod n)) := by ring
      _ = _ := by rw [h]; ring

private lemma reverse_multiple_of_palindrome (n bound : ℕ)
    (hn : 0 < n) (hnd : ¬ 10 ∣ n) :
    ∃ k : ℕ, bound < k ∧ n ∣ Nat.ofDigits 10 (Nat.digits 10 (k * n)).reverse := by
  obtain ⟨start, period, hp, hperiod⟩ := eventual_pow_period n hn.ne'
  -- Place the digits of n in the least significant positions and mirror them above the zeros.
  let w := Nat.digits 10 n
  let blocks := start + 2 * w.length + bound * n + 1
  let width := period * blocks
  let gap := width - 2 * w.length
  let word := w ++ List.replicate gap 0 ++ w.reverse
  let all := repeatDigits word n
  have hwidth : blocks ≤ width := by
    unfold width
    exact Nat.le_mul_of_pos_left blocks hp
  have hlen : word.length = width := by
    simp [word, gap]
    dsimp [blocks] at hwidth
    omega
  have hshift : w.length + gap = width - w.length := by
    dsimp [gap, blocks] at *
    omega
  have hstart : start ≤ w.length + gap := by
    rw [hshift]
    dsimp [blocks] at hwidth
    omega
  have hwordVal : Nat.ofDigits 10 word = n + 10 ^ (w.length + gap) * Nat.ofDigits 10 w.reverse := by
    simp [word, Nat.ofDigits_append, Nat.ofDigits_digits, Nat.ofDigits_replicate_zero, pow_add, mul_assoc, w]
  have hstable : (10 : ZMod n) ^ word.length * ((Nat.ofDigits 10 word : ℕ) : ZMod n) =
      ((Nat.ofDigits 10 word : ℕ) : ZMod n) := by
    have hncast : (n : ZMod n) = 0 := ZMod.natCast_self n
    rw [hlen, hwordVal]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hncast, zero_add, ← mul_assoc, ← pow_add, add_comm width]
    exact congrArg (fun x : ZMod n => x * ((Nat.ofDigits 10 w.reverse : ℕ) : ZMod n))
      (hperiod _ hstart blocks)
  -- Every copy has the same residue, so n copies sum to zero modulo n.
  have hallVal : n ∣ Nat.ofDigits 10 all := by
    change n ∣ Nat.ofDigits 10 (repeatDigits word n)
    rw [← ZMod.natCast_eq_zero_iff, ofDigits_repeat_mod word hstable n, ZMod.natCast_self, zero_mul]
  have hw : w = n % 10 :: Nat.digits 10 (n / 10) := Nat.digits_def' (by decide) hn
  have hwordrev : word.reverse = word := by
    simp [word, List.reverse_append, List.append_assoc]
  have hallrev : all.reverse = all := by
    simp [all, repeatDigits, List.reverse_flatten, hwordrev]
  have hworddigits : ∀ d ∈ word, d < 10 := by
    intro d hd
    simp only [word, List.mem_append, List.mem_reverse] at hd
    rcases hd with (hd | hd) | hd
    · exact Nat.digits_lt_base (by decide) hd
    · obtain rfl := List.eq_of_mem_replicate hd
      decide
    · exact Nat.digits_lt_base (by decide) hd
  have hldigits : ∀ d ∈ all, d < 10 := by
    intro d hd
    obtain ⟨xs, hx, hd⟩ := List.mem_flatten.mp hd
    obtain rfl := List.eq_of_mem_replicate hx
    exact hworddigits d hd
  have hallCons : all = word ++ repeatDigits word (n - 1) := by
    have heq : n = (n - 1) + 1 := by omega
    unfold all
    conv_lhs => rw [heq]
    rfl
  have hallHead : all.head? = some (n % 10) := by rw [hallCons]; simp [word, hw]
  have hallLast : ∀ h : all ≠ [], all.getLast h ≠ 0 := by
    intro h
    have hlast : all.getLast? = some (n % 10) := by
      rwa [← List.head?_reverse, hallrev]
    rw [List.getLast?_eq_some_getLast h] at hlast
    have hmod : n % 10 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hnd
    exact fun he => hmod ((Option.some.inj hlast).symm.trans he)
  have hrevpos : 0 < Nat.ofDigits 10 w.reverse := by
    by_contra! hzero
    have hnonzero := Nat.digits_zero_of_eq_zero (b := 10) (by decide)
      (Nat.eq_zero_of_le_zero hzero)
    have hmem : n % 10 ∈ w.reverse := by simp [hw]
    exact hnd (Nat.dvd_of_mod_eq_zero (hnonzero _ hmem))
  have hwordLarge : bound * n < Nat.ofDigits 10 word := by
    have hExp : bound * n ≤ w.length + gap := by
      rw [hshift]
      dsimp [blocks] at hwidth
      omega
    have hpw : w.length + gap < 10 ^ (w.length + gap) := Nat.lt_pow_self (by decide)
    rw [hwordVal]
    have hle := Nat.le_mul_of_pos_right (10 ^ (w.length + gap)) hrevpos
    omega
  have hallLarge : bound * n < Nat.ofDigits 10 all := by
    rw [hallCons, Nat.ofDigits_append]
    omega
  obtain ⟨k, hk⟩ := hallVal
  refine ⟨k, ?_, ?_⟩
  · have hmul : bound * n < k * n := by rwa [mul_comm k n, ← hk]
    exact Nat.lt_of_mul_lt_mul_right hmul
  · rw [mul_comm k n, ← hk, Nat.digits_ofDigits 10 (by decide) _ hldigits hallLast, hallrev]
    exact ⟨k, hk⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  constructor
  · intro h h10
    obtain ⟨k, hk, hdiv⟩ := h 0
    have hm : k * n ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hk hn)
    have hne : Nat.digits 10 (k * n) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm
    have hhead : (Nat.digits 10 (k * n)).reverse.head! =
        (Nat.digits 10 (k * n)).getLast hne := by
      rw [List.head!_eq_head?_getD, List.head?_reverse, List.getLast?_eq_some_getLast hne]
      rfl
    have hl : (Nat.digits 10 (k * n)).getLast hne < 10 :=
      Nat.digits_lt_base (by decide) (List.getLast_mem hne)
    have hz := Nat.mod_eq_zero_of_dvd (h10.trans hdiv)
    rw [Nat.ofDigits_mod_eq_head!, hhead, Nat.mod_eq_of_lt hl] at hz
    exact Nat.getLast_digit_ne_zero 10 hm hz
  · intro h bound
    exact reverse_multiple_of_palindrome n bound hn h
