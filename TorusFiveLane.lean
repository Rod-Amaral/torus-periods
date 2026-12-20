import TorusFiveCore

/-! Resolve a fixed first slope into its five possible second digits. -/
namespace Torus.Five.Core
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (G : Core T)

def carry (i s t : K) := (rep (G.B i)-rep s*rep i-rep t)/5
def lane (i s t j : K) := (G.carry i s t:K) + (G.C i j-s*j)

theorem reduce {i j s t : K} (l : G.B i = s*i+t) {x : I} (hx : x ∈ G.cell i j)
    (v : K) (r : ℤ) (e : G.lane i s t j = v*i + (r:K)) :
    (25:ℤ) ∣ G.Z x - (rep s + 5*rep v)*(x.val:ℤ) - (rep t+5*r) := by
  obtain ⟨k,hk⟩ := G.loc i j x hx
  obtain ⟨w,hw⟩ := G.code i j x hx
  have dv := five_dvd (rep (G.B i)-rep s*rep i-rep t) (by
    simp only [Int.cast_sub,Int.cast_mul,cast_rep,l]
    ring)
  have hc : 5*G.carry i s t = rep (G.B i)-rep s*rep i-rep t := Int.mul_ediv_cancel' dv
  have q := five_dvd (G.carry i s t + (rep (G.C i j)-rep s*rep j)-rep v*rep i-r) (by
    simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,cast_rep]
    unfold lane at e
    linear_combination e)
  obtain ⟨d,hd⟩ := q
  refine ⟨w-rep s*k-rep v*(rep j+5*k)+d,?_⟩
  rw [hk,hw]
  linear_combination 5*hd-hc

theorem limit (s v : K) : s.val+5*v.val < 5^2 := by
  have a : s.val < 5 := ZMod.val_lt s
  have b : v.val < 5 := ZMod.val_lt v
  omega

def field (s t v : K) (r : ℤ) := G.toLayer.view (j:=0) (by decide)
  (limit s v) 0 (rep t+5*r)

theorem include_cell {i j s t v : K} {r : ℤ} (l : G.B i = s*i+t)
    (e : G.lane i s t j = v*i + (r:K)) :
    G.cell i j ⊆ (G.field s t v r).col i := by
  intro x hx
  obtain ⟨k,hk⟩ := G.loc i j x hx
  apply G.toLayer.select (j:=0) (by decide) (limit s v) 0 (rep t+5*r) (G.incl _ _ hx) (q:=x.val)
  · ring
  · simpa only [rep,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using G.reduce l hx v r e
  have q : (5:K) = 0 := by decide
  rw [hk]
  simp [q]

theorem regular {s : K} (ok : s ≠ 0 ∨ G.d = 3) (t v : K) (r : ℤ) :
    (G.field s t v r).regular := by
  rcases ok with ne|last
  · refine Or.inl ⟨by exact (by decide : 0 < 2),?_⟩
    change ¬ (5:ℕ) ∣ s.val + 5*v.val
    rw [← ZMod.natCast_eq_zero_iff]
    have q : (5:K) = 0 := by decide
    simpa [q] using ne
  exact Or.inr last

theorem outer (last : G.d = 3) (rich : ∀ i, G.heavy i) (s t : K) (l : ∀ i, G.B i = s*i+t) :
    ∃ (V : View T) (v : K → K), V.regular ∧
      ∀ i j, G.C i j - s*j = v i → 2 ≤ (V.col i).card := by
  refine ⟨G.field s t 0 0,fun i => -(G.carry i s t:K),Or.inr last,?_⟩
  intro i j h
  exact (rich i j).trans (card_le_card (G.include_cell (l i)
    (v:=0) (r:=0) (by simp [lane,h])))

def score (s t h : K) (x : I) := (G.Z x - rep s * (x.val:ℤ) - (rep t+5*rep h))/25
def through (i h v : K) := rep h - rep v * rep i

theorem adjust {i j s t h : K} (l : G.B i = s*i+t) (e : G.lane i s t j = h)
    {x : I} (hx : x ∈ G.cell i j) (v : K) :
    ((G.field s t v (through i h v)).Y x : K) = (G.score s t h x : K) - v*j := by
  obtain ⟨k,hk⟩ := G.loc i j x hx
  have dvd := G.reduce l hx 0 (rep h) (by simp [e])
  have rz : rep 0 = 0 := by simp [rep]
  rw [rz,mul_zero,add_zero] at dvd
  have hs : 25*G.score s t h x = G.Z x - rep s * (x.val:ℤ) - (rep t+5*rep h) :=
    Int.mul_ediv_cancel' dvd
  have hw : (G.field s t v (through i h v)).Y x =
      G.score s t h x - rep v*(rep j+5*k) := by
    change (G.Z x - (((s.val+5*v.val:ℕ):ℤ))*(x.val:ℤ) -
      (rep t+5*through i h v))/25 = _
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    change (G.Z x - (rep s + 5*rep v)*(x.val:ℤ) - (rep t+5*through i h v))/25 = _
    have H : G.Z x - (rep s + 5*rep v)*(x.val:ℤ) - (rep t+5*through i h v) =
        25*(G.score s t h x - rep v*(rep j+5*k)) := by
      unfold through
      linear_combination -hs - 5*rep v*hk
    rw [H,Int.mul_ediv_cancel_left _ (by decide : (25:ℤ) ≠ 0)]
  have q : (5:K) = 0 := by decide
  rw [hw]
  simp [q]

#print axioms outer
#print axioms adjust
end Torus.Five.Core
