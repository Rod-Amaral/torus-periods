import TorusFiveGroups

/-! A full set of outside directions fixes one further output digit.
    Assemble the fixed digits across any selection of rows. -/
namespace Torus.Five
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data}

def dropDigit (z : ℤ) (h : K) := (z-rep h)/5

theorem digits {z : ℤ} {h : K} (e : (z:K) = h) :
    z = rep h+5*dropDigit z h := by
  have dv := five_dvd (z-rep h) (by simp [e])
  unfold dropDigit
  rw [Int.mul_ediv_cancel' dv]
  ring

namespace Layer
variable (L : Layer T)

theorem frozen (ht : Valid T) {d : ℕ} (lev : L.d=d+1)
    {i j h : K} {x y : I} (hx : x ∈ L.group i h j) (hy : y ∈ L.group i h j)
    (all : ∀ s, s ≠ 0 → Outside T x d s) :
    (dropDigit (L.Z y) h : K) = dropDigit (L.Z x) h := by
  obtain ⟨mx,ex,u,eu⟩ := L.info hx
  obtain ⟨my,ey,v,ev⟩ := L.info hy
  have e : (y.val:ℤ)-x.val = 25*(v-u) := by rw [ev,eu];ring
  have r : ((T y).val:ℤ)-(T x).val =
      5^(d+2)*(dropDigit (L.Z y) h-dropDigit (L.Z x) h) := by
    rw [L.value y my,L.value x mx,lev,pow_add _ d 1,pow_add _ d 2]
    linear_combination 5*(5:ℤ)^d*(digits ey) - 5*(5:ℤ)^d*(digits ex)
  have a := lock ht (by have := L.le;omega) all e r
  rwa [Int.cast_sub,sub_eq_zero] at a

def Stable (i h : K) :=
  ∀ j, ∀ x ∈ L.group i h j, ∀ y ∈ L.group i h j,
    (dropDigit (L.Z y) h : K) = dropDigit (L.Z x) h

theorem stable (ht : Valid T) (lev : L.d=2) {i b h : K}
    (rich : L.Heavy i b) (bh : b ≠ h) : L.Stable i h :=
  fun _ _ hx _ hy => L.frozen ht (d:=1) lev hx hy (L.row_slope lev hx rich bh)

theorem fixRow {i h : K} (p : L.Stable i h) (j : K) :
    ∃ c : K, ∀ x ∈ L.group i h j, (dropDigit (L.Z x) h:K) = c := by
  by_cases ne : (L.group i h j).Nonempty
  · obtain ⟨x,hx⟩ := ne
    exact ⟨_,fun _ hy => p j x hx _ hy⟩
  exact ⟨0,fun x hx => (ne ⟨x,hx⟩).elim⟩

theorem assemble (f : K → K) (P : K → Prop)
    (fixed : ∀ i, P i → L.Stable i (f i)) :
    ∃ G : Core T, G.toLayer = L ∧ G.B = f ∧
      (∀ i, P i → ∀ j, G.cell i j = L.group i (f i) j) ∧
      ∀ i, P i → ∀ j, ∀ x ∈ L.group i (f i) j,
        (dropDigit (L.Z x) (f i):K) = G.C i j := by
  classical
  have pick (i j : K) : ∃ c : K, P i → ∀ x ∈ L.group i (f i) j, (dropDigit (L.Z x) (f i):K) = c := by
    by_cases pi : P i
    · obtain ⟨c,hc⟩ := L.fixRow (fixed i pi) j
      exact ⟨c,fun _ => hc⟩
    exact ⟨0,fun hp => (pi hp).elim⟩
  choose C hc using pick
  let cells (i j : K) := if P i then L.group i (f i) j else ∅
  have mem (i j : K) (x : I) (hx : x ∈ cells i j) : P i ∧ x ∈ L.group i (f i) j := by
    by_cases pi : P i
    · exact ⟨pi,by simpa [cells,pi] using hx⟩
    simp [cells,pi] at hx
  let G : Core T := {
    toLayer := L
    cell := cells
    B := f
    C := C
    incl := fun _ _ _ h => (L.info (mem _ _ _ h).2).1
    loc := fun _ _ _ h => (L.info (mem _ _ _ h).2).2.2
    code := by
      intro i j x hx
      obtain ⟨pi,hh⟩ := mem i j x hx
      have ex := (L.info hh).2.1
      refine ⟨dropDigit (dropDigit (L.Z x) (f i)) (C i j),?_⟩
      linear_combination (digits ex) + 5*(digits (hc i j pi x hh)) }
  exact ⟨G,rfl,rfl,(fun i pi j => by simp [G,cells,pi]),fun i pi j => hc i j pi⟩

#print axioms assemble
end Layer
end Torus.Five
