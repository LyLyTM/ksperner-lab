# ksperner-lab — họ k-Sperner hợp bị chặn: công thức Frankl đúng ở quy mô nhỏ, nén dịch chuyển thường thì sai

Mô phỏng chính xác quy mô nhỏ bài toán của **Proof of Frankl's
conjectures on k-Sperner families with bounded unions** (Yongtao Li,
Yongjiang Wu, [arXiv:2612.34910](https://arxiv.org/abs/2612.34910),
nộp 21/12/2026). Chỉ đọc abstract nên đây là **tái dựng tường minh**,
không phải tái lập bài báo. Abstract công bố: họ F ⊆ 2^[n] là
k-Sperner nếu không chứa chuỗi k+1 tập lồng nhau, s-union nếu
|A ∪ B| ≤ s mọi A, B ∈ F; với n > s và 2 ≤ k ≤ r = ⌊s/2⌋, đặt
b = r−k+1, thì s = 2r họ cực trị **duy nhất** là mọi tập cỡ b…r, còn
s = 2r+1 cực đại là Σ_{j=b}^r C(n,j) + max_G (|G| − |Δ_b G|) với G
chạy trên các họ giao nhau của (r+1)-tập và Δ_b G là các b-tập nằm
trong thành viên của G (khẳng định tác giả công bố, chưa tái lập
chứng minh).

## Mô hình tái dựng

- Tập lưu bitmask nguyên; ứng viên là mọi tập cỡ ≤ s. Kiểm khả thi
  trực tiếp: chiều cao chuỗi dài nhất (DP) và hợp lớn nhất mọi cặp.
- Tối ưu chính xác bằng branch-and-bound trên ứng viên, rẽ nhánh tập
  lớn trước (hai tập cỡ ≤ r không bao giờ xung đột hợp), cận đếm thô
  + cận LYM phân số theo mức, chiều cao chuỗi tăng dần down/up kèm
  undo trail; đếm số họ cực trị bằng cùng bộ máy. Thư viện chuẩn
  thuần, trọng số LYM chính xác bằng Fraction.
- Hạng tử s lẻ max_G (|G| − |Δ_b G|): branch-and-bound chính xác quy
  mô nhỏ; ứng viên cấu trúc sao (mọi (r+1)-tập chứa một phần tử cố
  định) và đầy đủ trên t tập (mọi (r+1)-tập trong một t-tập,
  t ≤ 2r+1); cận trên Kruskal–Katona + Erdős–Ko–Rado.
- Nén dịch chuyển (shifting) một cặp, họ đã nén (shifted) tối ưu
  chính xác bằng ràng buộc tiền lệ, census vét cạn n=4.
- Heuristic greedy ngẫu nhiên hoá + hoán đổi 1-lấy-2 cho n lớn hơn;
  các chế độ biên k=1 (Milner), s≥n (Erdős), k>r, k=r+1, n=s.

## Phát hiện chính (benchmark 8 bảng, ~85 giây)

- **Công thức khớp tối ưu chính xác mọi ca thử**: 12 ca (n=5…10,
  s=4/5/6, k=2/3) đều bằng công thức abstract, gồm ca s lẻ
  (6,5,2)=26 và (7,5,2)=36. Nhưng độ khó chứng minh lệch hẳn theo
  chẵn lẻ: s=4 chỉ 89–661 nút B&B, còn (7,5,2) tốn 6,59 triệu nút
  (~16 giây) — mức r+1 của s lẻ là nơi mọi xung đột thật sự nằm.
  (8,5,2) chưa chứng minh được trong ngân sách nút đã thử.
- **Tính duy nhất s chẵn đúng nguyên văn**: đếm toàn bộ họ cực trị
  cho đúng **1** ở cả 5 ca (n=5…9, s=4, k=2).
- **Sao không phải lúc nào cũng là G tối ưu**: Δ_b của sao là *mọi*
  b-tập nên giá trị sao chỉ C(n−1,r) − C(n,b); họ đầy đủ trên
  (2r+1)-tập thắng khi n gần s: (6,2,1) 5 > 4 (nên cực trị
  (6,5,2)=26, dùng sao chỉ được 25), (8,3,2) 14 gấp đôi sao 7,
  (12,5,3) 297 > 242. Cận trên KK+EKR **chặt đúng** ở các ca họ đầy
  đủ thắng, nhưng **lệch đúng 1** ở các ca sao thắng với b=1
  (7,2,1): cận 9 so thật 8 — hai cực trị EKR và KK không cùng một
  họ đạt; ở (13,5,4) cận lỏng tới 309 so ứng viên tốt nhất 132.
- **Nén dịch chuyển thường phá tính Sperner**: census vét cạn n=4
  (65.536 họ × 6 phép nén): hợp lớn nhất **không bao giờ** tăng
  (0 lần), nhưng chiều cao chuỗi tăng ở 18.480 cặp; 72/168 phản
  chuỗi bị một phép nén tạo thành chuỗi (ví dụ {{1},{0,2}} nén
  (0,1) thành {{0},{0,2}}). Hệ quả đo được: tối ưu trên họ đã nén ở
  (6,5,2) là 25 < 26 thật — rút gọn về họ shifted là **sai**, đúng
  lý do abstract phải dùng "paired compressions" thay vì nén thường.
- **LYM chỉ chặt ở s chẵn**: họ cực trị s chẵn bão hoà LYM đúng bằng
  k; s lẻ trọng số LYM chỉ 10/7 < 2 ở (7,5,2), 18/5 < 4 ở (10,9,4) —
  ràng buộc hợp mới là ràng buộc cắn. Profile s lẻ có thể mất hẳn
  mức b: cực trị (7,5,2) không còn singleton nào (21 cặp + 15 bộ ba
  sao), vì Δ_1 của sao quét sạch mức 1.
- **Heuristic không chạm được xây dựng**: greedy ngẫu nhiên hoá 40
  lần khởi động lại tốt nhất chỉ 791 so xây dựng 1.111 ở (12,9,4),
  327 so 550 ở (11,8,3); thêm hoán đổi 1-lấy-2 vẫn không vượt xây
  dựng ở mọi ca n=9…12 đã thử.
- **Biên ngoài giả thiết khớp các định lý cổ điển**: k=1 cho đúng
  C(n,r) (Milner) ở (6,4,1)/(8,4,1); s=n cho k mức lớn nhất (Erdős)
  ở (6,6,2)=35; k>r tối ưu là mọi tập cỡ ≤ r ở (6,4,5)=22 và
  (7,4,5)=29; k=r+1 tối ưu là mức 0…r ở (7,6,4)=64 — công thức mức
  b…r kéo dài tự nhiên qua biên k=r+1 với b=0.

## Chạy

```bash
python3 -m unittest discover -s tests   # 21 test
python3 -u -m benchmarks.bench           # 8 bảng, ~85 giây
```

## English summary

Exact small-scale simulation of k-Sperner families with bounded
unions (arXiv:2612.34910, abstract only — an explicit
reconstruction). Branch and bound over candidate sets (largest
first, LYM fractional bound, incremental chain heights) confirms
the abstract's formula in all 12 cases tested and counts exactly
one extremal family in the even-s cases, as claimed; odd s is far
harder to certify ((7,5,2) needs 6.6M nodes vs under 700 for s=4).
For the odd-s term max_G (|G| − |Δ_b G|), the star is not always
optimal: the complete family on 2r+1 points wins when n is close
to s (5 vs 4 at (6,2,1), 14 vs 7 at (8,3,2)), and a
Kruskal–Katona+EKR upper bound is tight exactly in those cases
while overshooting by exactly 1 when the star wins with b=1.
Plain shifting preserves unions (0 violations in an exhaustive
n=4 census) but creates chains (72 of 168 antichains broken), so
the shifted-restricted optimum at (6,5,2) is 25 < 26 — naive
compression is an invalid reduction, matching the abstract's use
of paired compressions. Randomised greedy never reaches the
construction at n=9…12, and boundary regimes recover Milner
(k=1), Erdős (s≥n) and levels-≤r (k>r) optima exactly.

MIT License. Tác giả: Ly Ly.
