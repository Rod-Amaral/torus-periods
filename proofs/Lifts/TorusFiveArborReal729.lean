import TorusFiveArborRealLaw
import TorusFiveArborNineTimes
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Genuine
variable {h e : ℕ} {u z l : ℤ}

open Box Box.Cycle Box.Cycle.Pattern

theorem Breach.trim (A:Breach m n e) (N:0<n) (E:e≤d) (D:d+3≤2*m):¬Splits m d:=by
  obtain ⟨α,I,F,H,J,u,L,T⟩:=A
  obtain ⟨i,j,k,X,Y,Z,P,Q,R⟩:=two_lt_card_iff.mp T
  have K:({i,j,k}:Finset α).card≤2*m-d:=by
    have :=card_insert_le i ({j,k}:Finset α)
    have :=card_le_two (a:=j) (b:=k)
    omega
  obtain ⟨V,B,_,W⟩:=exists_subsuperset_card_eq (subset_univ _) K
    (by rw [card_univ];omega)
  simp only [insert_subset_iff,singleton_subset_iff] at B
  intro S
  apply (pair_safe (S α F n N H V (by omega)) L).not_gt
  exact two_lt_card_iff.mpr ⟨i,j,k,mem_filter.mpr ⟨B.1,(mem_filter.mp X).2⟩,
    mem_filter.mpr ⟨B.2.1,(mem_filter.mp Y).2⟩,mem_filter.mpr ⟨B.2.2,(mem_filter.mp Z).2⟩,P,Q,R⟩

theorem exact (hp:p.Prime) (ha:0<a) (D:d+3≤2*p^a):
    Splits (p^a) d ↔ p^a=2 ∨ d<edge p a:=by
  constructor
  · intro A
    by_contra! R
    have P:=hp.two_le.trans (Nat.le_self_pow ha.ne' p)
    obtain ⟨n,N,H⟩:=fails hp ha (by omega)
    exact H.trim N R.2 D A
  exact fun H _ _ _ N F _ B=>(power_laws hp ha d).2.1.mpr H _ _ _ N F _ B.ge

theorem Breach.raise (A:Breach m n d) (D:n∣r):Breach m r d:=by
  obtain ⟨α,I,F,H,J,L,T⟩:=A
  refine ⟨α,I,F,?_,J,L,T⟩
  intro i j k X Y Z Q
  obtain ⟨s,t,u,v,B,C,E,G⟩:=Q
  exact H i j k X Y Z ⟨s,t,u,v,B,C.of_dvd (Int.ofNat_dvd.mpr D),
    E,G.of_dvd (Int.ofNat_dvd.mpr D)⟩

theorem sharp729:Breach 729 (3^21) 52:=by
  have E:Pencil.heightIndex 3 6≤15:=by
    rcases Pencil.Fuse.Arbor.candidates729 with H|H <;>exact H.le.trans (by decide)
  exact (sharp Nat.prime_three (by decide:2≤6)).raise
    (pow_dvd_pow _ (show 6+Pencil.heightIndex 3 6≤21 by omega))

theorem cutoff729 (d:ℕ) : Partitions 729 d ↔ d≤51:=by
  have K:Partitions 729 d ↔ 729=2 ∨ d<52:=(power_laws Nat.prime_three (by decide:0<6) d).2.1
  rw [K];omega

end Genuine

end Torus.Projection.Energy.Fill
