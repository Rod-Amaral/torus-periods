import TorusFiveDensityFrequency
import TorusFiveDensityGain
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}

theorem limited (pd:1<D) (good:∀ q∈S,q.Prime ∧ D<q)
    (pk:0<K) (big:1<N) (length:D^2≤N)
    (far:(12*(D+S.sup id)+4)^(8*K*D)≤N)
    (sub:T⊆upto N) (slow:∀ m∈T,exactFormula m≤m^K)
    (many:∀ m∈T,8*K*D≤score S m) (clean:∀ m∈T,NoSquare D m) :
    D*T.card≤2*N := by
  let V := (upto N).filter (fun p => p^(8*K*D)≤N^K)
  have mem : 1∈V := mem_filter.mpr ⟨mem_upto.mpr ⟨Nat.one_pos,big.le⟩,
    by rw [one_pow];exact Nat.pow_pos (by omega)⟩
  let Y := V.max' ⟨_,mem⟩
  have prop := mem_filter.mp (V.max'_mem ⟨_,mem⟩)
  apply sparse (Y:=Y) big (mem_upto.mp prop.1).1 prop.2 length (by omega) sub _ pk
  intro m hm p hp dp
  obtain ⟨pm,le⟩ := mem_upto.mp (sub hm)
  apply V.le_max'
  apply mem_filter.mpr
  refine ⟨mem_upto.mpr ⟨hp.pos,(Nat.le_of_dvd pm dp).trans le⟩,?_⟩
  by_cases high:12*(D+S.sup id)+4≤p
  · exact (Nat.pow_le_pow_right hp.pos (many _ hm)).trans
      ((prime_gain pd good pm (clean _ hm) hp dp high).trans
        ((slow _ hm).trans (Nat.pow_le_pow_left le K)))
  exact (Nat.pow_le_pow_left (le_of_not_ge high) _).trans (far.trans (Nat.le_pow pk))

theorem density_count (pd:1<D) (pk:0<K) :
    ∃ M:ℕ,∀ N:ℕ,M≤N → ∀ T:Finset ℕ,T⊆upto N →
      (∀ m∈T,exactFormula m≤m^K) → D*T.card≤4*N := by
  classical
  have e : D≤8*K*D := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨S,good,M,lim⟩ := frequency D _ pd e
  refine ⟨M+D^2+(12*(D+S.sup id)+4)^(8*K*D)+2,?_⟩
  intro N hn T sub slow
  let live (m:ℕ) := 8*K*D≤score S m
  let V := T.filter live
  have few : D*(T.filter (fun m => ¬live m)).card ≤ N := by
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (lim N (by omega))
    intro m hm
    exact mem_filter.mpr ⟨sub (mem_filter.mp hm).1,lt_of_not_ge (mem_filter.mp hm).2⟩
  have sq : D*(V.filter (fun m => ¬NoSquare D m)).card≤N :=
    sq_count (by omega) (fun _ hm => sub (mem_filter.mp (mem_filter.mp hm).1).1)
      (fun _ hm => (mem_filter.mp hm).2)
  have rest : D*(V.filter (NoSquare D)).card≤2*N :=
    limited pd good pk (by omega) (by omega) (by omega)
      (fun _ hm => sub (mem_filter.mp (mem_filter.mp hm).1).1)
      (fun _ hm => slow _ (mem_filter.mp (mem_filter.mp hm).1).1)
      (fun _ hm => (mem_filter.mp (mem_filter.mp hm).1).2) (fun _ hm => (mem_filter.mp hm).2)
  rw [←card_filter_add_card_filter_not (s:=T) live,mul_add]
  change D*V.card+_≤_
  rw [←card_filter_add_card_filter_not (s:=V) (NoSquare D),mul_add]
  omega

#print axioms limited
#print axioms density_count
end Torus.Distribution
