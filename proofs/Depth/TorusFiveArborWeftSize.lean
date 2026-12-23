import TorusFiveArborWeftCount
namespace Torus.Pencil.Stagger
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b g x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {r:ZMod 3}

theorem combined_hits (X:x<3^(a+1)) (R:r≠0) (W:d+j=a+(a+1)*g)
    (Y:y∈cell a j d r x) (V:v∈cell a j d r x):
    y≡v [MOD 3^(j+1)*2^(g+1)]:=by
  have P:=third_bit (one_index X R W Y) (one_index X R W V)
  have K:(2:ℤ)^(g+1)∣(v:ℤ)-y:=by rwa [sub_sub_sub_cancel_right] at P
  have M:=closer (mem_range.mp (cell_sub _ _ _ _ _ Y)) (mem_range.mp (cell_sub _ _ _ _ _ V)) K
  apply combined K
  apply line_equal R (mem_filter.mp Y).2.2 (mem_filter.mp V).2.2
  rw [W]
  exact (pow_dvd_pow _ (by omega)).trans M

def allowed_width (k:ℕ):ℕ:=∑g∈range (2*(k+1)),quota k g

def grant (a j d:ℕ) (r:F):ℕ:=if r=0 then 0 else
  ∑g∈range (2*(a-j+1)),if d+j=a+(a+1)*g then quota (a-j) g else 0

theorem cell_max (X:x<3^(a+1)) (J:j<a+1) (W:r≠0 ∨ (a+1)*(2*(a+1))≤d+1):
    (cell a j d r x).card≤grant a j d r:=by
  by_cases Z:(cell a j d r x).Nonempty
  · obtain ⟨y,Y⟩:=Z
    obtain ⟨U,E,M⟩:=mem_filter.mp Y
    have H:=mem_range.mp U
    have R:r≠0:=by
      rintro rfl
      exact top_empty X H (W.resolve_left (by simp)) E M
    obtain ⟨g,_,Q,L⟩:=hit_index X H R E M
    have N:x≠y:=by rintro rfl;exact E.2 (by simp)
    have T:=bit_bound X H N E Q
    have A:j+(a-j)=a:=by omega
    have G:g<2*(a-j+1):=index_limit (j:=j) (by rwa [A])
    rw [grant,ite_eq_right R]
    apply le_trans _ (single_le_sum (fun _ _=>Nat.zero_le _) (mem_range.mpr G))
    rw [ite_eq_left L]
    apply one_block (j:=j) _ (fun _ V _ W=>combined_hits X R L V W)
    rw [A]
    exact cell_sub _ _ _ _ _
  rw [not_nonempty_iff_eq_empty.mp Z,card_empty]
  exact Nat.zero_le _

theorem load_charge (a d x:ℕ) (r:F):
    load (a+1) d r (code a) x=∑j∈range (a+1),(cell a j d r x).card*3^j:=by
  unfold load wt
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  unfold cell
  rw [card_filter,sum_mul]
  simp only [ite_mul,one_mul,zero_mul]
end Torus.Pencil.Stagger
