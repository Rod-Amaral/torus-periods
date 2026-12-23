import TorusFiveTailPrimes
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}
variable {k a u x b:ℕ}

theorem many_composites (hm:0<m) (hs:4096*m^3≤N) (le:N≤scaleTop t)
    (many:3*k+4≤m.primeFactors.card) :
    N<32*32^t*m*(rareSet N k).card := by
  let a := Nat.log 4 (N/m)
  have size : 4096*m^2 ≤ N/m := (Nat.le_div_iff_mul_le hm).mpr
    (by rw [mul_assoc,←pow_succ];exact hs)
  have g : 4^6≤N/m := (Nat.le_mul_of_pos_right _ (Nat.pow_pos hm (n:=2))).trans size
  have ha : 6≤a := Nat.le_log_of_pow_le (by decide) g
  have base : 4^a≤N/m := Nat.pow_log_le_self _ (by omega)
  have hi : a≤32^t := (Nat.pow_le_pow_iff_right (by decide:1<2)).mp
    ((Nat.pow_le_pow_left (by decide : 2≤4) a).trans
      (base.trans ((Nat.div_le_self _ _).trans le)))
  have gap : N/m<4^a*4 := by
    simpa only [a,pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1<4) (N/m)
  have low : 16*m<2^a := by
    by_contra! h
    have v := Nat.pow_le_pow_left h 2
    rw [←pow_mul,mul_comm a,pow_mul,show 2^2=4 by decide,mul_pow] at v
    have w := Nat.pow_pos hm (n:=2)
    norm_num at v
    omega
  obtain ⟨S,pr,count⟩ := enough_primes ha
  have sub : S.image (m*·)⊆rareSet N k := by
    intro x h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    obtain ⟨prime,lt,top⟩ := pr p hp
    have mid : m*p≤N := (Nat.mul_le_mul_left m (top.trans base)).trans (Nat.mul_div_le _ _)
    have l := (Extension.growth_all hm prime (by omega)).1
    have high : N < p^3 := by
      have u : N<4^a*4*m := (Nat.div_lt_iff_lt_mul hm).mp gap
      have sq : 4^a≤p^2 := by
        have v := Nat.pow_le_pow_left lt.le 2
        rwa [←pow_mul,mul_comm a,pow_mul,show 2^2=4 by decide] at v
      rw [mul_assoc] at u
      rw [pow_succ p 2]
      exact u.trans_le (Nat.mul_le_mul sq (by omega))
    refine mem_filter.mpr ⟨mem_upto.mpr ⟨Nat.mul_pos hm prime.pos,mid⟩,
      prime.one_lt.trans_le (Nat.le_mul_of_pos_left _ hm),?_⟩
    have v := Nat.pow_lt_pow_left (mid.trans_lt high) (by omega:k+2≠0)
    rw [←pow_mul] at v
    exact v.trans_le ((Nat.pow_le_pow_right prime.pos (by omega:3*(k+2)≤2+m.primeFactors.card)).trans l)
  have card := card_le_card sub
  rw [card_image_of_injective _ (fun x y e => Nat.eq_of_mul_eq_mul_left hm e)] at card
  calc
    N < 4^a*4*m := (Nat.div_lt_iff_lt_mul hm).mp gap
    _ ≤ (8*32^t*(rareSet N k).card)*4*m := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (count.le.trans
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ hi) card)))
    _ = _ := by ring

#print axioms many_composites
end Torus.Distribution
