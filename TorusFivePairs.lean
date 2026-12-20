import TorusFiveAssemble

/-! A group paired with another heavy color has an extra fixed digit.
    Compare any two or three such groups. -/
namespace Torus.Five.Layer
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (L : Layer T) {i l k h b c s : K}

def Paired (i h : K) := L.Heavy i h ∧ ∃ b, b ≠ h ∧ L.Heavy i b

theorem collect (ht : Valid T) (lev : L.d = 2) (f : K → K) (P : K → Prop)
    (rich : ∀ i, P i → L.Paired i (f i)) :
    ∃ G : Core T, G.B = f ∧ (∀ i, P i → G.heavy i) ∧
      (∀ i, P i → ∀ j, G.cell i j = L.group i (f i) j) ∧
      ∀ i, P i → ∀ j, ∀ x ∈ L.group i (f i) j,
        (dropDigit (L.Z x) (f i):K) = G.C i j := by
  have stable' (i) (p : P i) : L.Stable i (f i) := by
    obtain ⟨_,ne,v⟩ := (rich i p).2
    exact L.stable ht lev v ne
  obtain ⟨G,_,e,m,n⟩ := L.assemble f P stable'
  refine ⟨G,e,?_,m,n⟩
  intro i hi j
  rw [m i hi]
  exact (rich i hi).1 j

theorem comparePair (ht : Valid T) (lev : L.d = 2) (il : i ≠ l)
    (p : L.Paired i h) (q : L.Paired l b) (sn : s ≠ 0) (e : b = h+s*(l-i))
    {j m : K} {x y : I} (hx : x ∈ L.group i h j) (hy : y ∈ L.group i h m)
    (same : (dropDigit (L.Z x) h:K) - s*j = (dropDigit (L.Z y) h:K) - s*m) : j = m := by
  let f (z : K) := if z = i then h else b
  let P (z : K) := z=i ∨ z=l
  have fi : f i = h := by simp [f]
  have fl : f l = b := by simp [f,il.symm]
  have pi : P i := Or.inl rfl
  have pl : P l := Or.inr rfl
  obtain ⟨G,B,rich,_,digit⟩ := L.collect ht lev f P (by
    intro z hz
    rcases hz with g|g
    · rw [g,fi];exact p
    rw [g,fl];exact q)
  have eq : sec G.B i l = s := by
    rw [sec,B,fi,fl,div_eq_iff (sub_ne_zero.mpr il.symm),e]
    ring
  have miss' := G.cross ht i l (rich i pi) (rich l pl) il (Or.inl (eq ▸ sn))
  rw [eq] at miss'
  have di := digit i pi
  rw [fi] at di
  rw [di j x hx,di m y hy] at same
  exact miss' same

theorem compareThree (ht : Valid T) (lev : L.d = 2) (il : i ≠ l) (ik : i ≠ k)
    (p : L.Paired i h) (q : L.Paired l b) (r : L.Paired k c)
    (sn : s ≠ 0) (e : b = h+s*(l-i)) (d : c = h+s*(k-i))
    (big : L.Marked i h) : l = k := by
  by_contra lk
  let f (z : K) := h+s*(z-i)
  let P (z : K) := z=i ∨ z=l ∨ z=k
  have fi : f i = h := by simp [f]
  have fl : f l = b := e.symm
  have fk : f k = c := d.symm
  have pi : P i := Or.inl rfl
  have pl : P l := Or.inr (Or.inl rfl)
  have pk : P k := Or.inr (Or.inr rfl)
  have H (z : K) (hz : P z) : L.Paired z (f z) := by
    rcases hz with g|g|g
    · rw [g,fi];exact p
    · rw [g,fl];exact q
    rw [g,fk];exact r
  obtain ⟨G,B,rich,size,_⟩ := L.collect ht lev f P H
  have line (z : K) : G.B z = s*z+(h-s*i) := by rw [B];unfold f;ring
  obtain ⟨j,hj⟩ := big.2
  have three : 3 ≤ (G.cell i j).card := by rw [size _ pi,fi];exact hj
  exact lk (G.trio ht sn il ik (rich i pi) (rich l pl) (rich k pk)
    (line _) (line _) (line _) three)

#print axioms comparePair
#print axioms compareThree
end Torus.Five.Layer
