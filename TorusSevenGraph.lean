import TorusSevenLift

/-! Repeated blocks and a short final digit give a transversal at every width 7^a. -/
namespace Torus.Seven
open Digits

variable {a b x y z D i j : ℕ}

theorem graph (ha : 0 < a) (hx : x < 7^a) (hy : y < 7^a) (hz : z < 7^a)
    (nxy : x ≠ y) (nxz : x ≠ z) (nyz : y ≠ z) :
    ¬Flat (7^a) (7^need a) (pt a x) (pt a y) (pt a z) := by
  induction a using Nat.strongRecOn generalizing x y z with
  | ind a ih =>
    match a with
    | 0 => omega
    | 1 => exact Digits.graph (by decide : Nat.Prime 7) ha hx hy hz nxy nxz nyz
    | a+2 =>
      intro h
      by_cases xy : x%49 = y%49
      · by_cases xz : x%49 = z%49
        · have lt (u : ℕ) (hu : u < 7^(a+2)) : u/49 < 7^a :=
            (Nat.div_lt_iff_lt_mul (by decide : 0 < 49)).mpr (by rw [pow_add] at hu; exact hu)
          have ne {u v : ℕ} (hm : u%49 = v%49) (hn : u ≠ v) : u/49 ≠ v/49 := by omega
          have pos : 0 < a := by
            by_contra! hle
            have := Nat.eq_zero_of_le_zero hle
            subst a
            norm_num at hx hy
            omega
          have eq : need (a+2) = 5+need a := by unfold need; omega
          apply ih a (by omega) pos (lt _ hx) (lt _ hy) (lt _ hz) (ne xy nxy) (ne xz nxz)
            (ne (xy.symm.trans xz) nyz)
          rw [pow_add, mul_comm ((7:ℤ)^a),eq,pow_add] at h
          exact shrink (by decide : (7:ℤ)^2 ≠ 0) (by decide : (7:ℤ)^5 ≠ 0) h
            (diff_digit xy.symm) (pull a xy.symm) (diff_digit xz.symm) (pull a xz.symm)
        exact adjacent hx hy nxy xy xz h
      by_cases xz : x%49 = z%49
      · exact adjacent hx hz nxz xz xy h.swap
      by_cases yz : y%49 = z%49
      · exact adjacent hy hz nyz yz (Ne.symm xy) h.rotate
      exact low_block (a:=a+2) (b:=need (a+2)) (i:=digit x) (j:=digit y) (k:=digit z)
        (by omega) (by unfold need; omega)
        (fun q => xy (congrArg Fin.val q)) (fun q => xz (congrArg Fin.val q))
        (fun q => yz (congrArg Fin.val q)) (first_x (a+2) x) (first_y a x)
        (first_x (a+2) y) (first_y a y) (first_x (a+2) z) (first_y a z) h

def tag (a D i x : ℕ) : Point := (x,(i:ℤ)+7^D*pack a x)

theorem mixed (ha : 0 < a) (hx : x < 7^a) (hy : y < 7^a)
    (hi : i < 7^D) (hj : j < 7^D) (nxy : x ≠ y) (nij : i ≠ j) :
    ¬Flat (7^a) (7^(D + need a)) (tag a D i x) (tag a D i y) (tag a D j z) := by
  apply exclude (s:=0) (T:=D) (by decide : Nat.Prime 7) (by omega) (by omega)
  · simp
  · exact fun h => nxy ((mod_nat.mp h).eq_of_lt_of_lt hx hy)
  · simp only [tag]
    intro h
    have e := (Int.modEq_iff_dvd.mpr h)
    have h' : (i:ℤ) ≡ j [ZMOD (7:ℤ)^D] := low.symm.trans (e.trans low)
    change (i:ℤ) ≡ j [ZMOD (↑(7:ℕ):ℤ)^D] at h'
    rw [← Int.natCast_pow,Int.natCast_modEq_iff] at h'
    exact nij (h'.eq_of_lt_of_lt hi hj)
  · intro l _ hl d
    constructor
    · unfold need; omega
    · simp only [tag,add_sub_add_left_eq_sub, ← mul_sub]
      rw [Nat.add_comm, pow_add]
      exact mul_dvd_mul_left _ (shared d)

theorem same (ha : 0 < a) (hx : x < 7^a) (hy : y < 7^a)
    (hz : z < 7^a) (nxy : x ≠ y) (nxz : x ≠ z) (nyz : y ≠ z) :
    ¬Flat (7^a) (7^(D + need a)) (tag a D i x) (tag a D i y) (tag a D i z) := by
  intro h
  apply graph ha hx hy hz nxy nxz nyz
  rw [pow_add, ← one_mul ((7:ℤ)^a)] at h
  apply shrink one_ne_zero (by positivity : (7:ℤ)^D ≠ 0) h <;> simp [tag,pt,mul_sub]

#print axioms graph
theorem localCap (a b D t : ℕ) (ha : 0 < a) (ht : t ≤ 7^D)
    (hb : D + need a ≤ b) :
    ∃ f : Fin t × Fin (7^a) → Point, ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      Line (7^a) (7^b) (f i) (f j) (f k) →
      i.1 ≠ j.1 ∧ i.1 ≠ k.1 ∧ j.1 ≠ k.1 := by
  let f (i : Fin t × Fin (7^a)) := tag a D i.1.val i.2.val
  refine ⟨f, ?_⟩
  have pair (i j k : Fin t × Fin (7^a)) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      (h : Flat (7^a) (7^(D+need a)) (f i) (f j) (f k)) : i.1 ≠ j.1 := by
    obtain ⟨i,x⟩ := i
    obtain ⟨j,y⟩ := j
    obtain ⟨k,z⟩ := k
    change i ≠ j
    intro e
    subst j
    have xy : x.val ≠ y.val := fun he => ij (Prod.ext rfl (Fin.ext he))
    by_cases q : i = k
    · subst k
      exact same ha x.isLt y.isLt z.isLt xy (fun e => ik (Prod.ext rfl (Fin.ext e)))
        (fun e => jk (Prod.ext rfl (Fin.ext e))) h
    · exact mixed ha x.isLt y.isLt (i.isLt.trans_le ht) (k.isLt.trans_le ht)
        xy (fun e => q (Fin.ext e)) h
  intro i j k ij ik jk line
  obtain ⟨u,v,r,s,hx,hy,hz,hw⟩ := line
  simp only [Int.natCast_pow,Nat.cast_ofNat] at hx hy hz hw
  have h : Flat (7^a) (7^(D+need a)) (f i) (f j) (f k) :=
    ⟨u*r,u*s,v*r,v*s,hx.symm,hy.symm.of_dvd (pow_dvd_pow _ hb),
      hz.symm,hw.symm.of_dvd (pow_dvd_pow _ hb),by ring⟩
  exact ⟨pair i j k ij ik jk h, pair i k j ik ij jk.symm h.swap,
    pair j k i jk ij.symm ik.symm h.rotate⟩

theorem product (r s a b D : ℕ) (ha : 0 < a) (hr : 0 < r) (hs : 0 < s)
    (h : Nat.Coprime (r * s) 7) (ht : tau r s ≤ 7^D) (hb : D + need a ≤ b) :
    tau (r * 7^a) (s * 7^b) = 7^a * tau r s := by
  have hp : Nat.Prime 7 := by decide
  have hc := (h.pow_right a).mul_right (h.pow_right b)
  have hm := Nat.mul_pos hr (Nat.pow_pos hp.pos (n := a))
  have hn := Nat.mul_pos hs (Nat.pow_pos hp.pos (n := b))
  apply le_antisymm
  · obtain ⟨t, hcap, hle⟩ :=
      upper hr hs (Nat.pow_pos hp.pos) (Nat.pow_pos hp.pos) hc (tau_spec hm hn)
    exact hle.trans (Nat.mul_le_mul_left _ (le_tau hr hcap))
  · obtain ⟨g, hg⟩ := tau_spec hr hs
    obtain ⟨f, hf⟩ := localCap a b D (tau r s) ha ht hb
    let e := (Fintype.equivFinOfCardEq (α := Fin (tau r s) × Fin (7^a))
      (n := 7^a * tau r s) (by simp [Nat.mul_comm])).symm
    have lift (i : Fin (7^a * tau r s)) := glue hc (g (e i).1) (f (e i))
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

end Torus.Seven
