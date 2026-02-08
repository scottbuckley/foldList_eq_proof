import Mathlib.Data.Vector.Basic

/- AUX DEFINITIONS -/

inductive Fold where
  | Left
  | Right

def Fold.flip : Fold -> Fold
| Left => Right
| Right => Left

def alternate {α} (a b : α) : Nat → List α
| 0 => []
| n+1 => a :: alternate b a n

def interleave {α} : List α → List α → List α
| [], bs => bs
| as, [] => as
| a :: as, b :: bs => a :: b :: interleave as bs

/- MAIN DEFINITIONS -/

def foldList : Nat -> List Fold
| 0 => []
| n+1 => foldList n ++ [Fold.Right] ++ .reverse (.flip <$> foldList n)

def foldList' : Nat -> List Fold
| 0 => []
| n+1 => interleave
    (alternate .Right .Left (2^n))
    (foldList' n)

/- VARIOUS LEMMAS -/

@[simp] lemma Fold.flip_flip {a : Fold} :
  a.flip.flip = a := by cases a <;> simp [flip]

@[simp] lemma Fold.flip_comp_flip :
    Fold.flip ∘ Fold.flip = id := by
  ext x
  simp_all only [Function.comp_apply, flip_flip, id_eq]

@[simp] lemma Fold.flip_right : Fold.flip Fold.Right = Fold.Left := by simp [Fold.flip]

@[simp] lemma Fold.flip_left : Fold.flip Fold.Left = Fold.Right := by simp [Fold.flip]

@[simp, grind =] lemma length_foldList (n : Nat) :
    (foldList n).length = 2 ^ n - 1 := by
  induction n with
  | zero => simp [foldList]
  | succ n ih =>
    simp only [foldList, List.map_eq_map, List.append_assoc, List.cons_append, List.nil_append,
      List.length_append, ih, List.length_cons, List.length_reverse, List.length_map]
    have hh : 1 ≤ 2 ^ (n + 1) - 1 := by
      clear ih
      induction n <;> omega
    calc
      2 ^ n - 1 + (2 ^ n - 1 + 1) = 2 ^ n - 1 + 2 ^ n - 1 + 1 := by omega
      _ = 2 ^ (n+1) - 1 - 1 + 1 := by omega
      _ = 2 ^ (n+1) - 1 + 1 - 1 := Nat.sub_add_cancel hh
      _ = 2 ^ (n + 1) - 1 := by omega

@[simp] lemma alternate_zero {α} {a b : α} :
    alternate a b 0 = [] := by simp [alternate]

@[simp] lemma interleave_nil_left {α} {as : List α} :
    interleave [] as = as := by cases as <;> simp [interleave]

@[simp] lemma interleave_nil_right {α} {as : List α} :
    interleave as [] = as := by cases as <;> simp [interleave]

@[simp] lemma interleave_cons {α} {a : α} {as bs : List α} :
    interleave (a :: as) bs = a :: interleave bs as := by
  induction bs generalizing a as with
  | nil => simp_all [interleave]
  | cons b bs ih => rcases as with ⟨⟩|⟨a,as⟩ <;> simp_all [interleave]

@[simp, grind =] lemma length_alternate {α : Type*} {a b : α} (n : Nat) :
    (alternate a b n).length = n := by
  induction n generalizing a b with
  | zero => simp [alternate]
  | succ n ih => simp [alternate, ih]

@[simp] lemma length_interleave {α : Type*} (as bs : List α) :
    (interleave as bs).length = as.length + bs.length := by
  induction as generalizing bs with
  | nil => simp [interleave]
  | cons a as ih =>
    rcases bs with ⟨⟩|⟨b, bs⟩
    · simp [interleave]
    · simp_all [interleave]
      omega

@[simp, grind =] lemma length_foldList' (n : Nat) :
    (foldList' n).length = 2^n-1 := by
  induction n with
  | zero => simp [foldList']
  | succ n ih =>
    simp only [foldList', length_interleave, length_alternate]
    generalize h : (2 ^ n) = y
    omega

lemma List.append_congr {as as' bs bs' : List α} (eq1 : as = as') (eq2 : bs = bs') :
  as ++ bs = as' ++ bs' := by simp_all only

lemma take_interleave_even {α} {n : Nat} {as bs : List α} :
    n ≤ as.length →
    n ≤ bs.length →
    List.take (2*n) (interleave as bs) = interleave (List.take n as) (List.take n bs) := by
  intros h1 h2
  induction n generalizing as bs with
  | zero => simp_all
  | succ n ih =>
    rcases as with ⟨⟩|⟨a, as⟩
    · simp_all only [List.length_nil, Nat.le_zero_eq, Nat.add_eq_zero_iff,
      Nat.succ_ne_self, and_false]
    rcases bs with ⟨⟩|⟨b, bs⟩
    · simp_all only [List.length_cons, Nat.add_le_add_iff_right, List.length_nil, Nat.le_zero_eq,
      Nat.add_eq_zero_iff, Nat.succ_ne_self, and_false]
    simp_all only [List.length_cons, Nat.add_le_add_iff_right, interleave_cons, List.take_succ_cons]
    specialize ih (as := as) (bs := bs)
    specialize ih (by omega) (by omega)
    have h_arith : (2 * (n + 1)) = 2 * n + 2 := by omega
    rw [h_arith] ; clear h_arith
    simp [List.take, ih]

lemma take_interleave_odd {α} (n : Nat) {n_odd : Nat} {as bs : List α} :
    as.length ≥ n+1 →
    bs.length ≥ n →
    n_odd = 2*n+1 →
    List.take n_odd (interleave as bs) = interleave (List.take (n+1) as) (List.take n bs) := by
  intros h1 h2 h3
  cases h3
  induction n generalizing as bs with
  | zero =>
    rcases as with ⟨⟩|⟨a,as⟩
    · simp_all
    · simp_all
  | succ n ih =>
    rcases as with ⟨⟩|⟨a, as⟩
    · simp_all
    rcases bs with ⟨⟩|⟨b, bs⟩
    · simp_all
    simp_all only [ge_iff_le, List.length_cons, Nat.add_le_add_iff_right, interleave_cons,
      List.take_succ_cons, List.cons.injEq, true_and]
    specialize ih (as := as) (bs := bs)
    specialize ih (by omega) (by omega)
    have h_arith : (2 * (n + 1)) = 2 * n + 2 := by omega
    rw [h_arith] ; clear h_arith
    simp [List.take, ih]

lemma drop_interleave_odd {α} (n : Nat) {n_odd : Nat} {as bs : List α} :
    as.length ≥ n+1 →
    bs.length ≥ n →
    n_odd = 2*n+1 →
    List.drop n_odd (interleave as bs) = interleave (List.drop n bs) (List.drop (n+1) as):= by
  intros h1 h2 h3
  cases h3
  induction n generalizing as bs with
  | zero =>
    rcases as with ⟨⟩|⟨a,as⟩ <;> simp_all
  | succ n ih =>
    rcases as with ⟨⟩|⟨a, as⟩
    · simp_all
    rcases bs with ⟨⟩|⟨b, bs⟩
    · simp_all
    simp_all only [ge_iff_le, List.length_cons, Nat.add_le_add_iff_right, interleave_cons,
      List.drop_succ_cons]
    specialize ih (as := as) (bs := bs)
    specialize ih (by omega) (by omega)
    have h_arith : (2 * (n + 1)) = 2 * n + 2 := by omega
    rw [h_arith] ; clear h_arith
    simp [ih]

lemma drop_interleave_even {α} (n : Nat) {n_even : Nat} {as bs : List α} :
    as.length ≥ n →
    bs.length ≥ n →
    n_even = 2*n →
    List.drop n_even (interleave as bs) = interleave (List.drop n as) (List.drop n bs):= by
  intros h1 h2 h3
  cases h3
  induction n generalizing as bs with
  | zero =>
    rcases as with ⟨⟩|⟨a,as⟩
    · simp_all
    simp_all
  | succ n ih =>
    rcases as with ⟨⟩|⟨a, as⟩
    · simp_all
    rcases bs with ⟨⟩|⟨b, bs⟩
    · simp_all
    simp_all only [ge_iff_le, List.length_cons, Nat.add_le_add_iff_right, interleave_cons,
      List.drop_succ_cons]
    specialize ih (as := as) (bs := bs)
    specialize ih (by omega) (by omega)
    have h_arith : (2 * (n + 1)) = 2 * n + 2 := by omega
    rw [h_arith] ; clear h_arith
    simp [ih]

lemma take_alternate {α} {a b : α} {n m : Nat} (h : m ≥ n) :
    List.take n (alternate a b m) = alternate a b n := by
  induction n generalizing a b m with
  | zero => simp_all [alternate]
  | succ n ih =>
    rcases m with ⟨⟩|⟨m⟩
    · cases h
    · simp_all [alternate]

lemma drop_alternate_odd {α} {a b : α} {n m x : Nat} (h : m ≥ n) (h_odd : n = 2 * x + 1) :
    List.drop n (alternate a b m) = alternate b a (m-n) := by
  cases h_odd
  induction x generalizing m with
  | zero => cases m <;> simp_all [alternate]
  | succ x ih =>
    rcases m with ⟨⟩|⟨m⟩
    · cases h
    · specialize ih (m := m-1) (by omega)
      simp_all only [ge_iff_le, Nat.add_le_add_iff_right, alternate, List.drop_succ_cons,
        Nat.reduceSubDiff]
      rw [Nat.mul_succ 2 x]
      rcases m with ⟨⟩|⟨⟨⟩|⟨m⟩⟩
      · simp_all
      · simp_all
      simp_all only [Nat.add_one_sub_one, Nat.reduceSubDiff]
      exact ih

lemma drop_alternate_even {α} {a b : α} {n m x : Nat} (h : m ≥ n) (h_even : n = 2 * x) :
    List.drop n (alternate a b m) = alternate a b (m-n) := by
  cases h_even
  induction x generalizing m with
  | zero => cases m <;> simp_all [alternate]
  | succ x ih =>
    rcases m with ⟨⟩|⟨⟨⟩|⟨m⟩⟩
    · omega
    · omega
    · simp_all only [ge_iff_le]
      specialize ih (m := m) (by omega)
      rw [Nat.mul_succ 2 x]
      simp_all [List.drop, alternate]

lemma take_foldList_rec {n : Nat} :
    List.take (2 ^ n - 1) (foldList (n+1)) = foldList n := by
  simp [foldList]

lemma drop_extend_first {α} {as : List α} :
    List.drop n as = List.take 1 (List.drop n as) ++ List.drop (n+1) as := by
  exact Eq.symm (List.drop_take_append_drop as n 1)

@[simp]
lemma take_1_interleave {α} {as bs : List α} (h : as.length > 0) :
    List.take 1 (interleave as bs) = List.take 1 as := by
  rcases as with ⟨⟩|⟨a,as⟩ <;>
  rcases bs with ⟨⟩|⟨b,bs⟩ <;> simp_all [interleave]

lemma foldList_drop_first :
    List.drop (2 ^ n - 1) (foldList (n + 1)) = Fold.Right :: .reverse (.flip <$> foldList n) := by
  simp [foldList]

lemma foldList_drop_til_last :
    List.drop (2 ^ n) (foldList (n + 1)) = .reverse (.flip <$> foldList n) := by
  simp only [foldList]
  rw [List.drop_left']
  simp [Nat.sub_add_cancel Nat.one_le_two_pow]

lemma interleave_append_singleton {α} {a b : α} {as bs : List α} (h : as.length = bs.length + 1) :
    interleave (as ++ [a]) (bs ++ [b]) = interleave as bs ++ [b,a] := by
  induction as generalizing bs with
  | nil => simp_all
  | cons a' as ih =>
    rcases bs with ⟨⟩|⟨b,bs⟩
    · simp_all
    · simp_all

lemma interleave_reverse {α} {as bs : List α} (h : as.length = bs.length + 1) :
    interleave as.reverse bs.reverse = (interleave as bs).reverse := by
  induction as generalizing bs with
  | nil => simp
  | cons a as ih =>
    rcases bs with ⟨⟩|⟨b,bs⟩
    · simp_all
    · specialize ih (bs := bs)
      simp_all only [List.length_cons, Nat.add_right_cancel_iff,
        forall_const, List.reverse_cons, interleave_cons, List.append_assoc, List.cons_append,
        List.nil_append]
      rw [interleave_append_singleton (by simp_all [List.length_reverse])]
      simp_all

lemma alternate_reverse_even {α} {a b : α} {n x : Nat} (h : n = x * 2) :
    (alternate a b n).reverse = alternate b a n := by
  cases h
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Nat.succ_mul x 2]
    simp only [alternate, List.reverse_cons, ih, List.append_assoc, List.cons_append,
      List.nil_append]
    clear ih
    induction x with
    | zero => simp
    | succ x ih =>
      rw [Nat.succ_mul x 2]
      simp_all [alternate]

lemma interleave_map {α β} {as bs : List α} {f : α → β} :
    interleave (List.map f as) (List.map f bs) = List.map f (interleave as bs) := by
  induction as generalizing bs with
  | nil => simp
  | cons a as ih => rcases bs with ⟨⟩|⟨b,bs⟩ <;> simp_all

lemma alternate_fold_flip_spec {a b : Fold} {n : Nat} :
    Fold.flip <$> alternate a.flip b.flip n = alternate a b n := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    simp_all [alternate]


/- THE MAIN THEOREM WE ARE HERE FOR -/
theorem foldList_eq_foldList' :
    foldList' = foldList := by
  funext n
  induction n using Nat.twoStepInduction with
  | zero => simp [foldList, foldList']
  | one => simp [foldList, foldList', alternate]
  | more n ih1 ih2 =>
    unfold foldList' foldList
    simp only [ih2, List.map_eq_map, List.append_assoc, List.cons_append, List.nil_append]
    rw [← List.take_append_drop (2^(n+1)-1)
      (interleave (alternate Fold.Right Fold.Left (2 ^ (n+1))) (foldList (n+1)))]
    apply List.append_congr
    · rw [take_interleave_odd (2^n-1) _ _ (by grind)]
      · rw [take_alternate (by grind)]
        rw [take_foldList_rec]
        rw [← ih2]
        simp only [foldList']
        rw [← ih1]
        rw [Nat.sub_add_cancel Nat.one_le_two_pow]
      · simp only [length_alternate, ge_iff_le]
        rw [Nat.sub_add_cancel Nat.one_le_two_pow]
        grind
      · grind
    · rw [drop_extend_first]
      rw [drop_interleave_odd (2^n-1) (by grind) (by grind) (by grind)]
      rw [take_1_interleave (by grind)]
      rw [foldList_drop_first]
      simp only [List.map_eq_map, List.take_succ_cons, List.take_zero, List.cons_append,
        List.nil_append, List.cons.injEq, true_and]
      rw [drop_interleave_even (2^n) (by grind) (by grind) (by grind)]
      rcases n with ⟨⟩|⟨n⟩
      · simp [alternate, foldList, Fold.flip]
      · rw [drop_alternate_even (x := 2^n) (by grind) (Nat.pow_succ')]
        rw [foldList_drop_til_last]
        have h_arith : 2 ^ (n + 1 + 1) - 2 ^ n.succ = 2 ^ (n+1) := by grind
        rw [h_arith] ; clear h_arith
        simp only [List.map_eq_map]
        rw [← List.reverse_reverse (alternate Fold.Right Fold.Left (2 ^ (n + 1)))]
        rw [interleave_reverse (by grind)]
        rw [alternate_reverse_even (x := 2^n) (by omega)]
        rw [← alternate_fold_flip_spec]
        simp only [Fold.flip, List.map_eq_map, interleave_map, List.reverse_inj]
        congr
        rw [← ih2]
        unfold foldList'
        rw [ih1]
