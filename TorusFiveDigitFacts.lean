import TorusFiveBinaryTest

/-! A certificate of rigidity can split on a bit or propagate it along
a verified incidence. Each entry of the mask records one proved label. -/
namespace Torus.BinaryCases.Rigid
variable {p : ℕ}

structure Rules (p : ℕ) where
  live : Bool → ZMod p → Bool
  link : Bool → ZMod p → ZMod p → ZMod p → Bool

abbrev Color (p : ℕ) := Bool → ZMod p → Bool
def Respects (R : Rules p) (f : Color p) : Prop :=
  ∀ s x y z, R.link s x y z → f s x = f s y → f (!s) z = f s x

def Constant (R : Rules p) (f : Color p) : Prop :=
  ∀ s x, R.live s x → ∀ t y, R.live t y → f s x = f t y

def Fixed (R : Rules p) := ∀ f, Respects R f → Constant R f

variable [NeZero p]

def pos (s : Bool) (x : ZMod p) (v : Bool) :=
  x.val * 4 + (if s then 2 else 0) + (if v then 1 else 0)

def seen (m : ℕ) (s : Bool) (x : ZMod p) (v : Bool) := m.testBit (pos s x v)
def insert (m : ℕ) (s : Bool) (x : ZMod p) (v : Bool) := m ||| (2 ^ pos s x v)
def Sound (f : Color p) (m : ℕ) := ∀ s x v, seen m s x v → f s x = v

variable {m : ℕ} {f : Color p} {s v : Bool} {x : ZMod p}

omit [NeZero p] in
theorem empty (f : Color p) : Sound f 0 := by
  intro s x v h
  simp [seen] at h

theorem Sound.add (h : Sound f m) (e : f s x = v) :
    Sound f (insert m s x v) := by
  intro t y w g
  simp only [seen,insert,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at g
  rcases g with g|g
  · exact h t y w g
  have eq : pos s x v = pos t y w := g
  have hx : x.val = y.val ∧ s = t ∧ v = w := by
    cases s <;> cases t <;> cases v <;> cases w <;> simp [pos] at eq ⊢ <;> omega
  obtain ⟨eq',rfl,rfl⟩ := hx
  have xy : x = y := by simpa using congrArg (fun u : ℕ => (u : ZMod p)) eq'
  rwa [← xy]

def finish (R : Rules p) (m : ℕ) :=
  [false,true].all fun s => (List.range p).all fun i =>
    !(R.live s i) || seen m s (i : ZMod p) false

theorem done {R : Rules p} (h : Sound f m) (ok : finish R m) : Constant R f := by
  have zero (s x) (hx : R.live s x) : f s x = false := by
    have e := List.all_eq_true.mp (List.all_eq_true.mp ok s (by cases s <;> simp))
      x.val (List.mem_range.mpr x.val_lt)
    simp only [ZMod.natCast_zmod_val,hx,Bool.not_true,Bool.false_or] at e
    exact h s x false e
  exact fun s x hx t y hy => (zero _ _ hx).trans (zero _ _ hy).symm

#print axioms Sound.add
#print axioms done
end Torus.BinaryCases.Rigid
