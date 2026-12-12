import Mathlib

def wishpool_target_prop : Prop :=
  let isRack := fun (n : ℕ) (op : Fin n → Fin n → Fin n) =>
    (∀ x, Function.Bijective (op x)) ∧
      (∀ x y z, op x (op y z) = op (op x y) (op x z))
  let isIdempotent := fun (n : ℕ) (op : Fin n → Fin n → Fin n) =>
    ∀ x, op x x = x
  let isTwoReductive := fun (n : ℕ) (op : Fin n → Fin n → Fin n) =>
    ∀ x y u v, op (op x u) v = op (op y u) v
  let count := fun (n : ℕ) (law : (Fin n → Fin n → Fin n) → Prop) =>
    let Table := {op : Fin n → Fin n → Fin n // law op}
    let preserves := fun (f : Equiv.Perm (Fin n)) (a b : Table) =>
      ∀ x y, f (a.val x y) = b.val (f x) (f y)
    let iso : Setoid Table :=
      { r := fun a b => ∃ f, preserves f a b
        iseqv := by
          constructor
          · intro a
            exact ⟨Equiv.refl _, fun _ _ => rfl⟩
          · intro a b hab
            obtain ⟨f, hf⟩ := hab
            refine ⟨f.symm, ?_⟩
            intro x y
            apply f.injective
            change f (f.symm (b.val x y)) = f (a.val (f.symm x) (f.symm y))
            simpa only [Equiv.apply_symm_apply] using (hf (f.symm x) (f.symm y)).symm
          · intro a b c hab hbc
            obtain ⟨f, hf⟩ := hab
            obtain ⟨g, hg⟩ := hbc
            refine ⟨f.trans g, ?_⟩
            intro x y
            change g (f (a.val x y)) = c.val (g (f x)) (g (f y))
            rw [hf x y, hg (f x) (f y)] }
    Nat.card (Quotient iso)
  let rackProportion : ℕ → ℝ := fun n =>
    let order := n + 1
    (count order (fun op => isRack order op ∧ isTwoReductive order op) : ℝ) /
      (count order (isRack order) : ℝ)
  let quandleProportion : ℕ → ℝ := fun n =>
    let order := n + 1
    let isQuandle := fun op => isRack order op ∧ isIdempotent order op
    (count order (fun op => isQuandle op ∧ isTwoReductive order op) : ℝ) /
      (count order isQuandle : ℝ)
  let certifies := fun (proportion : ℕ → ℝ) (answer : Option ℝ) =>
    match answer with
    | some value => Filter.Tendsto proportion Filter.atTop (nhds value)
    | none => ∀ value : ℝ, ¬ Filter.Tendsto proportion Filter.atTop (nhds value)
  ∃ rackAnswer quandleAnswer : Option ℝ,
    certifies rackProportion rackAnswer ∧ certifies quandleProportion quandleAnswer
