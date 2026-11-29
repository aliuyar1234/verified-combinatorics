#pragma once
#include <array>
#include <charconv>
#include <cstdint>
#include <stdexcept>
#include <string_view>
#include <vector>

namespace forcing_records {
using Row = std::array<int, 6>;
using Board = std::vector<Row>;

inline Board seed(std::string_view text) {
  if (text.size() != 36)
    throw std::runtime_error("expected a six-row seed");
  Board rows(6);
  for (int row = 0; row < 6; ++row) {
    for (int part = 0; part < 6; ++part) {
      int label = text[6 * row + part] - '0';
      if (label < 0 || label > 5 || (part >= 4 && label != row))
        throw std::runtime_error("invalid projected seed");
      rows[row][part] = label;
    }
  }
  return rows;
}

inline std::uint64_t hexadecimal(std::string_view text) {
  std::uint64_t value;
  auto end = text.data() + text.size();
  auto result = std::from_chars(text.data(), end, value, 16);
  if (result.ec != std::errc{} || result.ptr != end)
    throw std::runtime_error("invalid hexadecimal field");
  return value;
}

struct Header {
  Row incoming;
  std::uint64_t query;
  std::size_t children;
};

inline Header header(std::string_view token) {
  auto field = [&]() {
    auto pos = token.find(',');
    auto value = hexadecimal(token.substr(0, pos));
    token = pos == token.npos ? std::string_view{} : token.substr(pos + 1);
    return value;
  };
  const auto digits = field();
  const auto query = field();
  const auto children = field();
  if (digits >> 24 || query >> 35 || children >= 256)
    throw std::runtime_error("forcing instruction exceeds its field width");
  Header h{{}, query, children};
  for (int p = 0; p < 6; ++p)
    h.incoming[p] = (digits >> (4 * p)) & 15;
  for (int j = 0; j < 5; ++j)
    if (((query >> (7 * j)) & 7) >= 6)
      throw std::runtime_error("invalid query part");
  return h;
}
} // namespace forcing_records
