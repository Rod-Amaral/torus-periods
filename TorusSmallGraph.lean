import TorusSmallLift

/-! A transversal using at most floor(5a/2)-1 output digits. -/
namespace Torus.Short
open Digits Cube
variable {p : ℕ} [Fact p.Prime] (C : Table p)

variable {a b x y z D i j : ℕ}

theorem graph (ho : 3 ≤ p) (ha : 0 < a) (hx : x < p^a) (hy : y < p^a) (hz : z < p^a)
    (nxy : x ≠ y) (nxz : x ≠ z) (nyz : y ≠ z) :
    ¬Flat ((p:ℤ)^a) ((p:ℤ)^need a) (pt C a x) (pt C a y) (pt C a z) := by
  induction a using Nat.strongRecOn generalizing x y z with
  | ind a ih =>
    match a with
    | 0 => omega
    | 1 =>
      have h := Digits.graph (Tree.prime p) ha hx hy hz nxy nxz nyz
      rw [show cost p 1 = need 1 by rw [cost,ite_eq_right (by omega : p ≠ 2)]; rfl] at h
      exact h
    | a+2 =>
      intro h
      by_cases xy : x%(p^2) = y%(p^2)
      · by_cases xz : x%(p^2) = z%(p^2)
        · have lt (u : ℕ) (hu : u < p^(a+2)) : u/(p^2) < p^a :=
            (Nat.div_lt_iff_lt_mul (Nat.pow_pos (Tree.prime p).pos)).mpr (by rw [pow_add] at hu; exact hu)
          have ne {u v : ℕ} (hm : u%(p^2) = v%(p^2)) (hn : u ≠ v) : u/(p^2) ≠ v/(p^2) := by
            intro eq
            apply hn
            have h := Nat.mod_add_div u (p^2)
            rw [hm,eq,Nat.mod_add_div] at h
            exact h.symm
          have pos : 0 < a := by
            by_contra! hle
            have := Nat.eq_zero_of_le_zero hle
            subst a
            rw [zero_add] at hx hy
            exact nxy ((Nat.mod_eq_of_lt hx).symm.trans (xy.trans (Nat.mod_eq_of_lt hy)))
          have eq : need (a+2) = 5+need a := by unfold need; omega
          apply ih a (by omega) pos (lt _ hx) (lt _ hy) (lt _ hz) (ne xy nxy) (ne xz nxz)
            (ne (xy.symm.trans xz) nyz)
          rw [pow_add, mul_comm ((p:ℤ)^a),eq,pow_add] at h
          exact shrink (pow_ne_zero 2 (nz p)) (pow_ne_zero 5 (nz p)) h
            (by rw [← Int.natCast_pow]; exact diff_digit xy.symm) (pull C a xy.symm) (by rw [← Int.natCast_pow]; exact diff_digit xz.symm) (pull C a xz.symm)
        exact adjacent C hx hy nxy xy xz h
      by_cases xz : x%(p^2) = z%(p^2)
      · exact adjacent C hx hz nxz xz xy h.swap
      by_cases yz : y%(p^2) = z%(p^2)
      · exact adjacent C hy hz nyz yz (Ne.symm xy) h.rotate
      exact low_block C (a:=a+2) (b:=need (a+2)) (i:=digit p x) (j:=digit p y) (k:=digit p z)
        (by omega) (by unfold need; omega)
        (fun q => xy (congrArg Fin.val q)) (fun q => xz (congrArg Fin.val q))
        (fun q => yz (congrArg Fin.val q)) (first_x C (a+2) x) (first_y C a x)
        (first_x C (a+2) y) (first_y C a y) (first_x C (a+2) z) (first_y C a z) h

def tag (a D i x : ℕ) : Point := (x,(i:ℤ)+(p:ℤ)^D*pack C a x)

theorem mixed (ha : 0 < a) (hx : x < p^a) (hy : y < p^a)
    (hi : i < p^D) (hj : j < p^D) (nxy : x ≠ y) (nij : i ≠ j) :
    ¬Flat ((p:ℤ)^a) ((p:ℤ)^(D + need a)) (tag C a D i x) (tag C a D i y) (tag C a D j z) := by
  apply exclude (s:=0) (T:=D) (Tree.prime p) (by omega) (by omega)
  · simp
  · exact fun h => nxy ((mod_nat.mp h).eq_of_lt_of_lt hx hy)
  · simp only [tag]
    intro h
    have e := (Int.modEq_iff_dvd.mpr h)
    have h' : (i:ℤ) ≡ j [ZMOD (p:ℤ)^D] := low.symm.trans (e.trans low)
    rw [← Int.natCast_pow,Int.natCast_modEq_iff] at h'
    exact nij (h'.eq_of_lt_of_lt hi hj)
  · intro l _ hl d
    constructor
    · unfold need; omega
    · simp only [tag,add_sub_add_left_eq_sub, ← mul_sub]
      rw [Nat.add_comm, pow_add]
      exact mul_dvd_mul_left _ (shared C d)

theorem same (ho : 3 ≤ p) (ha : 0 < a) (hx : x < p^a) (hy : y < p^a)
    (hz : z < p^a) (nxy : x ≠ y) (nxz : x ≠ z) (nyz : y ≠ z) :
    ¬Flat ((p:ℤ)^a) ((p:ℤ)^(D + need a)) (tag C a D i x) (tag C a D i y) (tag C a D i z) := by
  intro h
  apply graph C ho ha hx hy hz nxy nxz nyz
  rw [pow_add, ← one_mul ((p:ℤ)^a)] at h
  apply shrink one_ne_zero (pow_ne_zero D (nz p)) h <;> simp [tag,pt,mul_sub]

#print axioms graph
include C in
theorem localCap (ho : 3 ≤ p) (a b D t : ℕ) (ha : 0 < a) (ht : t ≤ p^D)
    (hb : D + need a ≤ b) :
    ∃ f : Fin t × Fin (p^a) → Point, ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      Line (p^a) (p^b) (f i) (f j) (f k) →
      i.1 ≠ j.1 ∧ i.1 ≠ k.1 ∧ j.1 ≠ k.1 := by
  let f (i : Fin t × Fin (p^a)) := tag C a D i.1.val i.2.val
  refine ⟨f, ?_⟩
  have pair (i j k : Fin t × Fin (p^a)) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      (h : Flat ((p:ℤ)^a) ((p:ℤ)^(D+need a)) (f i) (f j) (f k)) : i.1 ≠ j.1 := by
    obtain ⟨i,x⟩ := i
    obtain ⟨j,y⟩ := j
    obtain ⟨k,z⟩ := k
    change i ≠ j
    intro e
    subst j
    have xy : x.val ≠ y.val := fun he => ij (Prod.ext rfl (Fin.ext he))
    by_cases q : i = k
    · subst k
      exact same C ho ha x.isLt y.isLt z.isLt xy (fun e => ik (Prod.ext rfl (Fin.ext e)))
        (fun e => jk (Prod.ext rfl (Fin.ext e))) h
    · exact mixed C ha x.isLt y.isLt (i.isLt.trans_le ht) (k.isLt.trans_le ht)
        xy (fun e => q (Fin.ext e)) h
  intro i j k ij ik jk line
  obtain ⟨u,v,r,s,hx,hy,hz,hw⟩ := line
  simp only [Int.natCast_pow] at hx hy hz hw
  have h : Flat ((p:ℤ)^a) ((p:ℤ)^(D+need a)) (f i) (f j) (f k) :=
    ⟨u*r,u*s,v*r,v*s,hx.symm,hy.symm.of_dvd (pow_dvd_pow _ hb),
      hz.symm,hw.symm.of_dvd (pow_dvd_pow _ hb),by ring⟩
  exact ⟨pair i j k ij ik jk h, pair i k j ik ij jk.symm h.swap,
    pair j k i jk ij.symm ik.symm h.rotate⟩

include C in
theorem product (ho : 3 ≤ p) (r s a b D : ℕ) (ha : 0 < a) (hr : 0 < r) (hs : 0 < s)
    (h : Nat.Coprime (r * s) p) (ht : tau r s ≤ p^D) (hb : D + need a ≤ b) :
    tau (r * p^a) (s * p^b) = p^a * tau r s := by
  have hp := Tree.prime p
  have hc := (h.pow_right a).mul_right (h.pow_right b)
  have hm := Nat.mul_pos hr (Nat.pow_pos hp.pos (n := a))
  have hn := Nat.mul_pos hs (Nat.pow_pos hp.pos (n := b))
  apply le_antisymm
  · obtain ⟨t, hcap, hle⟩ :=
      upper hr hs (Nat.pow_pos hp.pos) (Nat.pow_pos hp.pos) hc (tau_spec hm hn)
    exact hle.trans (Nat.mul_le_mul_left _ (le_tau hr hcap))
  · obtain ⟨g, hg⟩ := tau_spec hr hs
    obtain ⟨f, hf⟩ := localCap C ho a b D (tau r s) ha ht hb
    let e := (Fintype.equivFinOfCardEq (α := Fin (tau r s) × Fin (p^a))
      (n := p^a * tau r s) (by simp [Nat.mul_comm])).symm
    have lift (i : Fin (p^a * tau r s)) := glue hc (g (e i).1) (f (e i))
    let F (i) := Classical.choose (lift i)
    apply le_tau hm
    refine ⟨F, ?_⟩
    intro i j k hij hik hjk hl
    obtain ⟨hi₁, hi₂, hi₃, hi₄⟩ := Classical.choose_spec (lift i)
    obtain ⟨hj₁, hj₂, hj₃, hj₄⟩ := Classical.choose_spec (lift j)
    obtain ⟨hk₁, hk₂, hk₃, hk₄⟩ := Classical.choose_spec (lift k)
    obtain ⟨h₁, h₂⟩ := (split hc _ _ _).mp hl
    obtain ⟨hij', hik', hjk'⟩ :=
      hf _ _ _ (e.injective.ne hij) (e.injective.ne hik) (e.injective.ne hjk)
        (line_congr hi₃ hi₄ hj₃ hj₄ hk₃ hk₄ h₂)
    exact hg _ _ _ hij' hik' hjk' (line_congr hi₁ hi₂ hj₁ hj₂ hk₁ hk₂ h₁)

#print axioms product

end Torus.Short
