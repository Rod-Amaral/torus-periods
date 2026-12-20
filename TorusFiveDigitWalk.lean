import TorusFiveDigitFacts

/-! A small proof interpreter for two-colour implications. Each command
has 19 bits, including up to three five-bit field elements. -/
namespace Torus.BinaryCases.Rigid
variable {p : ℕ} [NeZero p]

def index (p w i : ℕ) : ZMod p := ((w >>> i) % 32 : ℕ)

def walk (R : Rules p) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => false
  | n+1,w,m =>
    let s := w.testBit 2
    let v := w.testBit 3
    let x := index p w 4
    let y := index p w 9
    let z := index p w 14
    let tail := w >>> 19
    match w % 4 with
    | 0 => R.link s x y z && seen m s x v && seen m s y v &&
        (seen m (!s) z (!v) || walk R n tail (insert m (!s) z v))
    | 1 => R.link s x y z && seen m s x (!v) && seen m (!s) z v &&
        (seen m s y (!v) || walk R n tail (insert m s y v))
    | 2 => walk R n tail (insert m s x false) &&
        walk R n (tail >>> (19*((w >>> 9) % 1024))) (insert m s x true)
    | _ => finish R m

variable {R : Rules p} {f : Color p}

omit [NeZero p] in
theorem different {s v : Bool} {x y z : ZMod p} (ok : Respects R f)
    (link : R.link s x y z) (a : f s x = !v) (b : f (!s) z = v) :
    f s y = v := by
  have e := ok _ _ _ _ link
  rw [a,b] at e
  cases v <;> cases h : f s y <;> simp [h] at e ⊢

theorem sound (ok : Respects R f) {n w m : ℕ}
    (h : Sound f m) (proof : walk R n w m) : Constant R f := by
  induction n generalizing w m with
  | zero => simp [walk] at proof
  | succ n ih =>
    rw [walk] at proof
    dsimp only at proof
    split at proof
    · simp only [Bool.and_eq_true,Bool.or_eq_true] at proof
      obtain ⟨⟨⟨link,sa⟩,sb⟩,more⟩ := proof
      have a := h _ _ _ sa
      have b := h _ _ _ sb
      have c := (ok _ _ _ _ link (a.trans b.symm)).trans a
      rcases more with bad|more
      · have falseEq := c.symm.trans (h _ _ _ bad)
        simp at falseEq
      exact ih (h.add c) more
    · simp only [Bool.and_eq_true,Bool.or_eq_true] at proof
      obtain ⟨⟨⟨link,sa⟩,sc⟩,more⟩ := proof
      have b := different ok link (h _ _ _ sa) (h _ _ _ sc)
      rcases more with bad|more
      · have falseEq := b.symm.trans (h _ _ _ bad)
        simp at falseEq
      exact ih (h.add b) more
    · simp only [Bool.and_eq_true] at proof
      obtain ⟨a,b⟩ := proof
      cases eq : f (w.testBit 2) (index p w 4)
      · exact ih (h.add eq) a
      exact ih (h.add eq) b
    exact done h proof

def check (R : Rules p) (w : ℕ) : Bool :=
  walk R 96 (w >>> 6) (insert 0 (w.testBit 0) (index p w 1) false)

theorem check_sound {w : ℕ} (h : check R w) : Fixed R := by
  intro f ok
  let c := f (w.testBit 0) (index p w 1)
  let g : Color p := fun s x => decide (f s x ≠ c)
  have same (s x t y) : g s x = g t y ↔ f s x = f t y :=
    (show ∀ a b c : Bool, decide (a ≠ c) = decide (b ≠ c) ↔ a=b by decide) _ _ _
  have ok' : Respects R g := by
    intro s x y z link e
    exact (same _ _ _ _).mpr (ok _ _ _ _ link ((same _ _ _ _).mp e))
  have start : g (w.testBit 0) (index p w 1) = false := by simp [g,c]
  have eq := sound ok' ((empty g).add start) (show walk R 96 _ _ = true from h)
  exact fun s x hx t y hy => (same _ _ _ _).mp (eq s x hx t y hy)

#print axioms check_sound
end Torus.BinaryCases.Rigid
