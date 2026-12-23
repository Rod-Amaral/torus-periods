import TorusFiveBinaryLift

namespace Torus.BinaryLift
open Digits
variable {a b t r s : ℕ} {P : Fin t → Point} {d : Fin t → ℕ}
abbrev Index (t a : ℕ) := Fin t × Fin (2^a)
def pos (P : Fin t → Point) (b : ℕ) (d : Fin t → ℕ) (u : Index t a) := tile P b d u.1 u.2

theorem distinct (K : Keys P b d) (ha : 0<a) {u v w : Index t a}
    (uv : u≠v) (uw : u≠w) (vw : v≠w)
    (line : Line (2^(a+1)) (2^(b+2*a)) (pos P b d u) (pos P b d v) (pos P b d w)) :
    u.1≠v.1 ∧ u.1≠w.1 ∧ v.1≠w.1 := by
  have pair (i j k : Index t a) (ij : i≠j) (ik : i≠k) (jk : j≠k)
      (h : Flat ((2:ℤ)^(a+1)) ((2:ℤ)^(b+2*a)) (pos P b d i) (pos P b d j) (pos P b d k)) :
      i.1 ≠ j.1 := by
    intro e
    unfold pos at h
    rw [←e] at h
    exact separate K ha _ _ _ _ _ (fun h => ij (Prod.ext e h))
      (fun p h => ik (Prod.ext p h)) (fun p h => jk (Prod.ext (e.symm.trans p) h)) h
  obtain ⟨l,m,x,y,lx,ly,mx,my⟩ := line
  simp only [Int.natCast_pow,Nat.cast_ofNat] at lx ly mx my
  have h : Flat ((2:ℤ)^(a+1)) ((2:ℤ)^(b+2*a)) (pos P b d u) (pos P b d v) (pos P b d w) :=
    ⟨l*x,l*y,m*x,m*y,lx.symm,ly.symm,mx.symm,my.symm,by ring⟩
  exact ⟨pair u v w uv uw vw h,pair u w v uw uv vw.symm h.swap,
    pair v w u vw uv.symm uw.symm h.rotate⟩

theorem original (K : Keys P b d) (u : Index t a) :
    (pos P b d u).1 ≡ (P u.1).1 [ZMOD (2:ℕ)] ∧
    (pos P b d u).2 ≡ (P u.1).2 [ZMOD (2^b:ℕ)] := by
  constructor
  · simp only [pos,tile,Int.ModEq,Nat.cast_ofNat];omega
  rw [Int.natCast_pow,Nat.cast_ofNat]
  exact (low_dvd (pow_dvd_pow (2:ℤ) (by omega : b≤b+2))).trans (K.low _)

theorem projection {u v w : Index t a} (K : Keys P b d)
    (line : Line (2^(a+1)) (2^(b+2*a)) (pos P b d u) (pos P b d v) (pos P b d w)) :
    Line 2 (2^b) (P u.1) (P v.1) (P w.1) := by
  apply line_congr (original K u).1 (original K u).2 (original K v).1
    (original K v).2 (original K w).1 (original K w).2
  obtain ⟨l,m,x,y,lx,ly,mx,my⟩ := line
  have h : (↑(2:ℕ):ℤ) ∣ (↑(2^(a+1):ℕ):ℤ) := Int.natCast_dvd_natCast.mpr
    (dvd_pow_self _ (Nat.succ_ne_zero a))
  have g : (↑(2^b:ℕ):ℤ) ∣ (↑(2^(b+2*a):ℕ):ℤ) := Int.natCast_dvd_natCast.mpr
    (pow_dvd_pow _ (by omega))
  exact ⟨l,m,x,y,lx.of_dvd h,ly.of_dvd g,mx.of_dvd h,my.of_dvd g⟩

theorem lift (co : Nat.Coprime (r*s) 2) (c : Cap (r*2) (s*2^b) P) (K : Keys P b d)
    (a : ℕ) : HasCap (r*2^(a+1)) (s*2^(b+2*a)) (t*2^a) := by
  by_cases ha : a=0
  · subst a
    simpa using (show HasCap (r*2) (s*2^b) t from ⟨P,c⟩)
  have hc := (co.pow_right (a+1)).mul_right (co.pow_right (b+2*a))
  have base := co.mul_right (co.pow_right b)
  let e := (Fintype.equivFinOfCardEq (α:=Index t a) (n:=t*2^a) (by simp [Index])).symm
  have pick (i : Fin (t*2^a)) := glue hc (P (e i).1) (pos P b d (e i))
  choose f h using pick
  refine ⟨f,?_⟩
  intro i j k ij ik jk L
  obtain ⟨a₁,a₂,a₃,a₄⟩ := h i
  obtain ⟨b₁,b₂,b₃,b₄⟩ := h j
  obtain ⟨c₁,c₂,c₃,c₄⟩ := h k
  obtain ⟨p,q⟩ := (split hc _ _ _).mp L
  have left := line_congr a₁ a₂ b₁ b₂ c₁ c₂ p
  have right := line_congr a₃ a₄ b₃ b₄ c₃ c₄ q
  obtain ⟨x,y,z⟩ := distinct K (Nat.pos_of_ne_zero ha)
    (e.injective.ne ij) (e.injective.ne ik) (e.injective.ne jk) right
  exact c _ _ _ x y z ((split base _ _ _).mpr ⟨left,projection K right⟩)

#print axioms lift
end Torus.BinaryLift
