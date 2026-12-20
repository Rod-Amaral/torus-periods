import TorusFivePrefixing

/-! Any full cap gives one at the next width in at most three more digits. -/
namespace Torus.Pencil
open Torus.Tree Torus.Digits
variable {p a b x y z : ℕ} [Fact p.Prime] {w : ℕ → ℤ}

theorem two_digits (h : Lip p w) (ab : a ≤ b+1)
    (hx : x < p^(a+1)) (hy : y < p^(a+1)) (ne : x ≠ y)
    (dxy : x%p = y%p) (dxz : x%p ≠ z%p) :
    ¬Digits.Flat ((p:ℤ)^(a+1)) ((p:ℤ)^(stride p+b))
      (pair p (spread p w) x) (pair p (spread p w) y) (pair p (spread p w) z) := by
  apply exclude (s:=1) (T:=stride p-1) (prime p) (by omega)
  · omega
  · exact mod_nat.mpr (by rw [pow_one]; exact dxy)
  · exact fun d => ne ((mod_nat.mp d).eq_of_lt_of_lt hx hy)
  · exact apart (Ne.symm dxz)
  · intro i hi hia d
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    rw [show j+1+(stride p-1)=j+stride p by unfold stride;split <;> omega]
    exact ⟨by omega,spread_shared h d⟩

omit [Fact p.Prime] in
theorem Feasible.plain (h : Feasible p a (b+1) w) (hx : x < p^a) (hy : y < p^a)
    (hz : z < p^a) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ¬Digits.Flat ((p:ℤ)^a) ((p:ℤ)^b) (pair p w x) (pair p w y) (pair p w z) := by
  rintro ⟨X,Y,Z,W,rx,ry,sx,sy,e⟩
  apply h.free _ hx _ hy _ hz xy xz yz
  apply Digits.Flat.line
  rw [Nat.cast_pow,Nat.cast_pow,pow_succ' _ b]
  refine ⟨X,p*Y,Z,p*W,rx,?_,sx,?_,by linear_combination (p:ℤ)*e⟩
  · rw [Tree.pt,Tree.pt,← mul_sub]
    exact ry.mul_left'
  · rw [Tree.pt,Tree.pt,← mul_sub]
    exact sy.mul_left'

theorem Feasible.expanded (h : Feasible p a (b+1) w) (ab : a ≤ b+1)
    (hx : x < p^(a+1)) (hy : y < p^(a+1)) (hz : z < p^(a+1))
    (nxy : x ≠ y) (nxz : x ≠ z) (nyz : y ≠ z) :
    ¬Digits.Flat ((p:ℤ)^(a+1)) ((p:ℤ)^(stride p+b))
      (pair p (spread p w) x) (pair p (spread p w) y) (pair p (spread p w) z) := by
  have hp := prime p
  intro flat
  by_cases dxy : x%p = y%p
  · by_cases dxz : x%p = z%p
    · have lt (u : ℕ) (hu : u < p^(a+1)) : u/p < p^a :=
        (Nat.div_lt_iff_lt_mul hp.pos).mpr (by rwa [← pow_succ])
      have ne {u v : ℕ} (hm : u%p = v%p) (hn : u ≠ v) : u/p ≠ v/p := by
        intro e
        apply hn
        calc
          u = u%p + p*(u/p) := (Nat.mod_add_div u p).symm
          _ = v%p + p*(v/p) := by rw [e,hm]
          _ = v := Nat.mod_add_div v p
      apply h.plain (lt _ hx) (lt _ hy) (lt _ hz) (ne dxy nxy) (ne dxz nxz)
        (ne (dxy.symm.trans dxz) nyz)
      rw [pow_succ',pow_add] at flat
      have hn : (p:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
      exact shrink hn (pow_ne_zero _ hn) flat (diff_digit dxy.symm) (spread_diff dxy.symm)
        (diff_digit dxz.symm) (spread_diff dxz.symm)
    · exact two_digits h.lip ab hx hy nxy dxy dxz flat
  by_cases dxz : x%p = z%p
  · exact two_digits h.lip ab hx hz nxz dxz dxy flat.swap
  by_cases dyz : y%p = z%p
  · exact two_digits h.lip ab hy hz nyz dyz (Ne.symm dxy) flat.rotate
  exact three_digits (by omega) (by unfold stride; split <;> omega) dxy dxz dyz flat

theorem Feasible.prefix (h : Feasible p a (b+1) w) (ab : a ≤ b+1) :
    Feasible p (a+1) (stride p+b+1) (spread p w) := by
  refine ⟨spread_lip h.lip,?_⟩
  intro i hi j hj k hk ij ik jk line
  apply h.expanded ab hi hj hk ij ik jk
  obtain ⟨r,s,t,u,rx,ry,sx,sy⟩ := line
  simp only [Int.natCast_pow] at rx ry sx sy
  have flat : Digits.Flat ((p:ℤ)^(a+1)) ((p:ℤ)^(stride p+b+1))
      (Tree.pt p (spread p w) i) (Tree.pt p (spread p w) j) (Tree.pt p (spread p w) k) :=
    ⟨r*t,r*u,s*t,s*u,rx.symm,ry.symm,sx.symm,sy.symm,by ring⟩
  rw [pow_succ' _ (stride p+b),← one_mul ((p:ℤ)^(a+1))] at flat
  apply shrink one_ne_zero (Int.natCast_ne_zero.mpr (prime p).ne_zero) flat <;>
    simp [pair,Tree.pt,mul_sub]

theorem index_upper (p : ℕ) [Fact p.Prime] (ha : 0 < a) :
    heightIndex p (a+1) ≤ heightIndex p a + stride p := by
  have le := index_le p ha
  obtain ⟨z,hz⟩ := attained p ha
  obtain ⟨b,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show heightIndex p a ≠ 0 by omega)
  rw [eq] at hz le ⊢
  rw [show b+1+stride p=stride p+b+1 by omega]
  exact (feasible_iff (by omega : 0 < a+1)
    (by unfold stride;split <;> omega)).mp ⟨_,hz.prefix le⟩

#print axioms index_upper
end Torus.Pencil
